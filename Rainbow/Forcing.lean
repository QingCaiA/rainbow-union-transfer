import Rainbow.Certificate
import Rainbow.FanBudget
import Rainbow.Simultaneous

/-! The quota vector precedes the colouring, target and forbidden sets. -/
open Filter Finset
namespace Rainbow.Union

def Hard (mid : Bool) (r k n : ℕ) : Prop :=
  ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
    (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
    ∀ c : Fin n → Fin n → Fin k, Matches w c →
    ∃ (B : Finset (Fin k)) (b A : ℕ), Caps c univ B b A ∧ Window mid n b A ∧
      (r:ℝ)*cost n b A < mass c univ B

private theorem assemble {r k n b A : ℕ} {mid : Bool} (hk : 1 ≤ k) (w : Fin k → ℕ)
    (B : Finset (Fin k)) (ws : (∑ i, w i) = n.choose 2) (bp : 1 ≤ b) (sq : A ≤ b^2)
    (wa : ∀ i, w i ≤ A) (wb : ∀ i ∈ B, w i ≤ b)
    (win : Window mid n b A) (big : (r:ℝ)*cost n b A < ∑ i ∈ B, (w i:ℝ)) :
    Hard mid r k n := by
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨sc,m⟩
  refine ⟨B,b,A,⟨sc,bp,sq,fun i => (m i).le.trans (Nat.mul_le_mul_left _ (wa i)),
    fun i u => (m i).le.trans (Nat.mul_le_mul_left _ (wb i u))⟩,win,?_⟩
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => m i
  rw [hm]
  push_cast
  linarith only [big,show 0 ≤ ∑ i ∈ B, (w i:ℝ) from sum_nonneg fun _ _ => Nat.cast_nonneg _]

theorem hard_high (r : ℕ) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    Hard false r k ⌊scale k / L⌋₊ := by
  obtain ⟨L,p,h⟩ := eventual_strong r r
  refine ⟨L,p,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k u hk
  obtain ⟨_,b,A,w,B,ws,bp,sq,ba,n2,wa,wb,big⟩ := u
  exact assemble hk w B ws bp sq wa wb ⟨ba,n2,by simp⟩ (by unfold cost;linarith only [big])

private theorem log_charge {n b A : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (ab : A*b ≤ 2*n^2) (room : n^3 ≤ b^4) :
    (A:ℝ)*(1+Real.log n) ≤ 8*(b:ℝ)^2 := by
  let x := (n:ℝ)^((1:ℝ)/4)
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have pb : (0:ℝ) < b := by exact_mod_cast hb
  have xp : 0 < x := Real.rpow_pos_of_pos pn _
  have x4 : x^4 = (n:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast pn.le]
    norm_num
  have le : 1+Real.log n ≤ 4*x := by
    have l := Real.log_le_sub_one_of_pos xp
    unfold x at l ⊢
    rw [Real.log_rpow pn] at l
    linarith only [l]
  have g : (n:ℝ)^2*x ≤ (b:ℝ)^3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,x4]
    have h : (n:ℝ)^3 ≤ (b:ℝ)^4 := by exact_mod_cast room
    linarith only [pow_le_pow_left₀ (by positivity) h 3]
  apply le_of_mul_le_mul_right _ pb
  have u : (A:ℝ)*b ≤ 2*(n:ℝ)^2 := by exact_mod_cast ab
  linarith only [mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ A*(b:ℝ)),
    mul_le_mul_of_nonneg_right u xp.le,g]

theorem hard_middle (r : ℕ) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    Hard true r k ⌊cubeScale k / L⌋₊ := by
  obtain ⟨L,p,h⟩ := book_budget (9*r+1) (by omega)
  refine ⟨L,p,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k u hk
  let n := ⌊cubeScale k / L⌋₊
  obtain ⟨hn,b,A,w,B,ws,bp,sq,wa,wb,size,cap,room,ba,ab,big⟩ := u
  have n2 : n^2 ≤ b^3 := by rw [pow_two];exact (Nat.mul_le_mul_right n cap).trans size
  refine assemble hk w B ws bp sq wa wb ⟨ba,n2,fun _ => ⟨cap,size,room⟩⟩ ?_
  have l : (9*(r:ℝ)+1)*(b:ℝ)^2 < ∑ i ∈ B, (w i:ℝ) := by exact_mod_cast big
  unfold cost
  linarith only [l,sq_nonneg (b:ℝ),mul_le_mul_of_nonneg_left (log_charge hn bp ab room)
    (Nat.cast_nonneg r)]

noncomputable def rate (mid : Bool) := if mid then cubeScale else scale

theorem hard (mid : Bool) (r : ℕ) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    Hard mid r k ⌊rate mid k / L⌋₊ := by
  cases mid
  · exact hard_high r
  · exact hard_middle r

/-- One feasible vector for all certified targets in a fixed universe, even
after the realization and the forbidden vertices and colours are known. -/
theorem joint (mid : Bool) (r h : ℕ) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊rate mid k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (D : Finset (Fin n)) (F : Finset (Fin k)), D.card ≤ h → F.card ≤ h →
      ∀ (W : Type*) (X : Finset W) (G : W → W → Prop), Cert mid X G r →
        Safe c (univ \ D) F X G := by
  obtain ⟨L,p,g⟩ := hard mid (allowance r h)
  refine ⟨L,p,?_⟩
  filter_upwards [g,eventually_ge_atTop 1] with k a hk
  obtain ⟨w,ws,ex,u⟩ := a
  refine ⟨w,ws,ex,?_⟩
  intro c m D F small few W X G cert
  obtain ⟨B,b,A,H,win,big⟩ := u c m
  exact cert.avoid H (by simpa using win) ⟨0,hk⟩ D F small few (by simpa using big)

end Rainbow.Union
