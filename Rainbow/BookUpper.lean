import Rainbow.Exact
import Rainbow.FanBudget
import Rainbow.Simultaneous
open Finset
namespace Rainbow.Book
open Cuts
variable {k n t h K : ℕ} {X Y I : Type*}
set_option linter.unusedSectionVars false

open Realization Filter
variable {V : Type*} [DecidableEq V] {S : Finset V} {w : Money k}

/-- One monochromatic star extends a two-colour transversal on every spine. -/
lemma grow {x : V} (hx : x ∈ S) (sn : (S.erase x).card = n)
    {i : Fin k} (hi : n ≤ w i) (old : Ready (S.erase x) (spend w i n)) : Ready S w := by
  obtain ⟨c,sc,counts,sh⟩ := old
  let T := S.erase x
  let d := fun _ _ : V => i
  let g := glue T c d i
  have xy (z : V) : g x z = i := by simp [g,T,glue,d]
  have yx (z : V) : g z x = i := by simp [g,T,glue,d]
  have inside {y z : V} (hy : y ∈ T) (hz : z ∈ T) : g y z = c y z := by simp [g,glue,hy,hz]
  refine ⟨g,glue_sym sc (fun _ _ => rfl) T i,?_,?_⟩
  · intro j
    have a := glue_mass (A := T) (B := {x}) (by simp [T]) c d i j
    have he : T ∪ {x} = S := by
      have h : T ∪ {x} = insert x T := by ext y; simp [or_comm]
      rw [h]; exact insert_erase hx
    have he' : mass d {x} {j} = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_not_mem.mpr
      rintro ⟨u,v⟩ h
      obtain ⟨a',b',ne,_⟩ := mem_pairs.mp h
      exact ne ((mem_singleton.mp a').trans (mem_singleton.mp b').symm)
    change mass (glue T c d i) S {j} = _
    rw [he,he',card_singleton,mul_one,show T.card = n from sn,counts] at a
    have := refund hi j
    omega
  intro u hu v hv
  by_cases ux : u = x
  · subst u
    exact ⟨i,i,fun z _ => .inr (.inr (.inr (.inl (xy z))))⟩
  by_cases vx : v = x
  · subst v
    exact ⟨i,i,fun z _ => .inr (.inr (.inr (.inr (.inl (xy z)))))⟩
  have ut : u ∈ T := mem_erase.mpr ⟨ux,hu⟩
  have vt : v ∈ T := mem_erase.mpr ⟨vx,hv⟩
  obtain ⟨j,l',h'⟩ := sh u ut v vt
  refine ⟨j,l',?_⟩
  intro z hz
  by_cases a : z = x
  · subst z; exact .inl ((yx u).trans (yx v).symm)
  have zt : z ∈ T := mem_erase.mpr ⟨a,hz⟩
  rw [inside ut vt,inside ut zt,inside vt zt]
  exact h' z zt

theorem every_order (hk : 1 ≤ k) (ht : 1 ≤ t) (big : 64*k ≤ t^3)
    (size : t*t^3+2*t^3 ≤ n) (sn : S.card = n) (ws : (∑ i, w i) = edges n) :
    Ready S w := by
  induction n, size using Nat.le_induction generalizing S w with
  | base => exact base_host hk ht big sn (by rw [sn,ws])
  | succ n hn ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have m : 2*k < n := by omega
    rw [stepEdges] at ws
    have z : k*n < ∑ i, w i := by nlinarith [twice n]
    obtain ⟨i,hi⟩ := afford z
    have e : (S.erase x).card = n := by have := card_erase_add_one hx; omega
    have l' : n ≤ w i := by omega
    exact grow hx e l' (ih e (by have := spent l'; omega))

lemma parameters (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : ℕ, 1 ≤ t ∧ 64*k ≤ t^3 ∧ ((t*t^3 + 2*t^3:ℕ):ℝ) ≤ 12288*cubeScale k := by
  have ex : ∃ t : ℕ, 64*k ≤ t^3 :=
    ⟨64*k,by simpa using pow_le_pow_right₀ (by omega : 1 ≤ 64*k) (by decide : 1 ≤ 3)⟩
  let t := Nat.find ex
  have lo : 64*k ≤ t^3 := Nat.find_spec ex
  have ht : 2 ≤ t := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show t ≤ 1 by omega) 3
    rw [one_pow] at this
    omega
  have hprev : (t-1)^3 < 64*k := lt_of_not_ge (Nat.find_min ex (by change t-1 < t; omega))
  have up : t^3 ≤ 512*k := by
    have := Nat.pow_le_pow_left (show t ≤ 2*(t-1) by omega) 3
    rw [mul_pow] at this
    omega
  refine ⟨t,by omega,lo,?_⟩
  have cc : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,cubeScale_pow]
  have sum : t*t^3+2*t^3 ≤ 3*t^4 := by
    linarith only [Nat.mul_le_mul_right (t^3) ht,Nat.zero_le (t^4)]
  exact_mod_cast show (t*t^3+2*t^3)^3 ≤ 12288^3*k^4 from calc
    _ ≤ (3*t^4)^3 := Nat.pow_le_pow_left sum _
    _ = 3^3*(t^3)^4 := by ring
    _ ≤ 3^3*(512*k)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = _ := by ring

/-- The colouring is chosen before the number of pages. -/
theorem all_books {w : Fin k → ℕ} (hk : 1 ≤ k) (hn : 12288*cubeScale k ≤ n)
    (hw : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ Shield c univ ∧
      ∀ t : ℕ, 3 ≤ t → ¬ Graph.Copy c univ (adj t) := by
  obtain ⟨t,ht,big,up⟩ := parameters k hk
  obtain ⟨c,sc,m,g⟩ := every_order hk ht big (Nat.cast_le.mp (up.trans hn))
    (show (univ : Finset (Fin n)).card = n by simp) hw
  exact ⟨c,⟨sc,m⟩,g,fun _ h => no_three g h⟩

end Rainbow.Book
