import Rainbow.Charges
open Finset
namespace Rainbow.Book
open Cuts
variable {k n t h K : ℕ} {X Y I : Type*}
set_option linter.unusedSectionVars false

variable [Fintype X] [LinearOrder X] [Fintype I] [LinearOrder I]

theorem pay {R : ℕ} (hk : 1 ≤ k) (m : I → ℕ) (w : Money k) (U : Finset I)
    (up : ∀ x ∈ U, ∀ y, x < y → y ∈ U)
    (sum : (∑ i, w i) = (∑ x ∈ U, m x) + R)
    (ok : ∀ Z : Finset I, (∀ x ∈ Z, ∀ y, x < y → y ∈ Z) → ∀ x ∈ Z,
      k*m x ≤ (∑ z ∈ Z, m z)+R) :
    ∃ (p : I → Fin k) (w' : Money k), (∑ i, w' i) = R ∧
      ∀ i, w i = bill U m p i + w' i := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => ⟨0,hk⟩,w,by simpa using sum,by simp [bill]⟩
    let x := U.min' ne
    have hx : x ∈ U := min'_mem _ _
    have ex : ∃ i, m x ≤ w i := by
      by_contra! no
      have a := sum_lt_sum (s := (univ : Finset (Fin k))) (f := w)
        (g := fun _ => m x) (fun i _ => (no i).le) ⟨⟨0,hk⟩,mem_univ _,no _⟩
      rw [sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
      exact (not_lt_of_ge (ok U up x hx)) a
    obtain ⟨j,hj⟩ := ex
    have up' : ∀ z ∈ U.erase x, ∀ y, z < y → y ∈ U.erase x := by
      intro z hz y lt
      have a := (mem_erase.mp hz).2
      have h : x ≤ z := min'_le _ _ a
      exact mem_erase.mpr ⟨ne_of_gt (h.trans_lt lt),up z a y lt⟩
    have sum' : (∑ i, spend w j (m x) i) = (∑ z ∈ U.erase x, m z)+R := by
      have := spent hj
      have := sum_erase_add U m hx
      omega
    obtain ⟨p,v,sv,eq⟩ := ih (U.erase x) (erase_ssubset hx) _ up' sum'
    let f := Function.update p x j
    refine ⟨f,v,sv,?_⟩
    intro i
    have h : bill U m f i = bill (U.erase x) m p i + if i = j then m x else 0 := by
      unfold bill
      rw [← sum_erase_add _ _ hx]
      congr 1
      · apply sum_congr rfl
        intro z hz
        simp [f,(mem_erase.mp hz).1]
      · simp [f,eq_comm]
    rw [h]
    have := refund hj i
    have := eq i
    omega

noncomputable def rowDue (K h : ℕ) (x : X) :=
  price (fun x : X => x) x + (2*K-h)

theorem row_ok (big : 64*k ≤ K) (hh : h ≤ K) (U : Finset X)
    (up : ∀ x ∈ U, ∀ y, x < y → y ∈ U) (x : X) (hx : x ∈ U) :
    k*rowDue K h x ≤ (∑ y ∈ U, rowDue K h y)+K*K := by
  have sub : univ.filter (fun y => x < y) ⊆ U :=
    fun _ g => up x hx _ (mem_filter.mp g).2
  have hi : rowDue K h x ≤ U.card+2*K := by
    unfold rowDue
    rw [star_price]
    have := card_le_card sub
    omega
  have lo : U.card*K ≤ ∑ y ∈ U, rowDue K h y := below U _ fun y _ =>
    by unfold rowDue; omega
  apply le_trans (Nat.mul_le_mul_left k hi)
  rw [mul_add,mul_comm k U.card]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ (by omega : k ≤ K)).trans lo)
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))

theorem collect (hk : 1 ≤ k) (big : 64*k ≤ K) (hh : h ≤ K)
    (ht : 1 ≤ t) (htk : t*h = K) (ht2 : h = t*t)
    (ax : Fintype.card X = t*K) (v : Y → I) [Fintype Y] [LinearOrder Y]
    (by' : Fintype.card Y = 2*K) (fib : ∀ i, (univ.filter (fun y => v y = i)).card = 2*h)
    {w : Money k} (hw : (∑ i, w i) = edges (t*K + 2*K)) :
    ∃ (p : X → Fin k) (q : I → Fin k) (w' : Money k), (∑ i, w' i) = K*K ∧
      ∀ j, w j = bill univ (price v) q j + (bill univ (rowDue K h) p j + w' j) := by
  let R := (∑ x : X, rowDue K h x)+K*K
  have re : R = edges (t*K)+(t*K)*(2*K) := by
    unfold R rowDue
    rw [sum_add_distrib,total_price,sum_const,smul_eq_mul,card_univ,ax]
    have h' : 2*K-h+h = 2*K := Nat.sub_add_cancel (by omega)
    linarith only [congrArg (fun z : ℕ => (t*K)*z) h',congrArg (fun z : ℕ => z*K) htk]
  have sum : (∑ i, w i) = (∑ i, price v i) + R := by
    rw [hw,cross,total_price,by',re]; omega
  have ok (Z : Finset I) (i : I) :
      k*price v i ≤ (∑ z ∈ Z, price v z)+R := by
    have e := price_cap v i
    rw [fib,by'] at e
    have a : 2*(k*(2*(2*h)*(2*K))) + t*K ≤ (t*K)*(t*K) := by
      have z : t ≤ h := by rw [ht2]; exact Nat.le_mul_of_pos_right _ ht
      have id : (t*K)*(t*K) = h*K*K := by rw [ht2]; ring
      have t' : t*K ≤ 16*k*h*K := by
        have g := Nat.mul_le_mul (by omega : 1 ≤ 16*k) (Nat.mul_le_mul_right K z)
        linarith only [g]
      linarith only [Nat.mul_le_mul_right (h*K) big,id,t',Nat.zero_le (k*h*K)]
    have a' : k*(2*(2*h)*(2*K)) ≤ edges (t*K) := by
      have := twice (t*K)
      omega
    exact ((Nat.mul_le_mul_left k e).trans a').trans (by rw [re]; omega)
  obtain ⟨q,u,su,eq⟩ := pay hk _ w univ (by simp) sum (fun Z _ i _ => ok Z i)
  obtain ⟨p,w',sw,eq'⟩ := pay hk _ u univ (by simp) su (row_ok big hh)
  exact ⟨p,q,w',sw,fun i => by rw [eq,eq']⟩
end Rainbow.Book
