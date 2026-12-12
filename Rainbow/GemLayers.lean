import Rainbow.Omissions
/-! Combine the lists on successively smaller vertex sets. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Gem
open Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}

noncomputable def width (q : ℕ) := 200*(q+1)
noncomputable def penalty (q : ℕ) := 100*(width q)^3

private lemma potential (u v b A d e K : ℕ)
    (hp : 0 < b) (h : 4*v ≤ u) (h' : b ≤ u)
    (old : b*(v+b)*e ≤ v*K*A) (inc : 8*u*d ≤ K*A) :
    b*(u+b)*(d+e) ≤ u*K*A := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v+b by omega)
  have a : (v+b)*(u+b)*d ≤ (u-v)*K*A := by
    calc
      _ ≤ (2*u)*(2*u)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (u-v)*(8*u*d) := by
        have : u ≤ 2*(u-v) := by omega
        linarith only [Nat.mul_le_mul_right (u*d) this]
      _ ≤ _ := by rw [mul_assoc (u-v) K]; exact Nat.mul_le_mul_left _ inc
  have eq : (u-v)+v = u := Nat.sub_add_cancel (by omega)
  linarith only [Nat.mul_le_mul_left b a,Nat.mul_le_mul_left (u+b) old,
    congrArg (fun z : ℕ => z*b*K*A) eq]

/-- Accumulated lists on successive sets of decreasing size. The bound
on the list length is deliberately coarser than logarithmic. -/
theorem layers [Fintype C] (H : Caps c S B b A) (supply : Supply c S o q) (lim : Limited c S o b) (cap : S.card ≤ A)
    (sub : T ⊆ S) :
    ∃ U ⊆ T, U.card ≤ width q*b ∧ ∃ (D : V → Finset C) (L : ℕ),
      L^2*b ≤ 16*(width q*q)^2*T.card ∧ (∀ x ∈ S, (D x).card ≤ L) ∧
      b*(T.card+b)*(∑ x ∈ S, count (T \ U)
        (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x)) ≤ T.card*penalty q*(A*S.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases sm : T.card ≤ width q*b
    · exact ⟨T,Subset.rfl,sm,fun _ => ∅,0,by simp,by simp,by simp [count,sel]⟩
    let M := width q
    let a := T.card/M
    have pm : 1 ≤ M := by unfold M width; omega
    have ab : b ≤ a := (Nat.le_div_iff_mul_le pm).mpr (by rw [mul_comm]; exact (not_le.mp sm).le)
    have pa := H.pos.trans ab
    have lo : M*a ≤ T.card := Nat.mul_div_le _ _
    have aT : a ≤ T.card := Nat.div_le_self _ _
    have hi : T.card ≤ 2*M*a := by
      have h : T.card < T.card/M*M + M := Nat.lt_div_mul_add pm
      have h' : M ≤ M*a := Nat.le_mul_of_pos_right _ pa
      rw [mul_comm (T.card/M)] at h
      change T.card < M*a+M at h
      linarith
    let s := A/a+1
    obtain ⟨P⟩ := supply s
    obtain ⟨P₀⟩ := supply b
    have ha : A ≤ a*s := by
      have e : A < A/a*a+a := Nat.lt_div_mul_add pa
      unfold s
      rw [mul_add,mul_comm a (A/a),mul_one]
      exact e.le
    let Bad := sel T fun v => s < (nbr c S {o} v).card
    have small : Bad.card ≤ 2*a := by
      have hs : 0 < s := Nat.succ_pos _
      have cs := cap_many H (Subset.refl S)
        (show Bad ⊆ S from fun _ h => sub (mem_sel.mp h).1) o (m := s)
        (fun _ h => (show s < _ from (mem_sel.mp h).2).le)
      apply Nat.le_of_mul_le_mul_right _ hs
      linarith only [cs,ha]
    let W := Bright c T a \ Bad
    let R := T \ W
    have sw : W ⊆ T := fun _ h => (mem_sel.mp (mem_sdiff.mp h).1).1
    have sr : R ⊆ T := sdiff_subset
    have half : 4*R.card ≤ T.card := by
      have d : (Bright c T a).card ≤ W.card + Bad.card := card_le_card_sdiff_add_card
      have h := bright_size H.sym P₀ sub lim a
      have e : R.card + W.card = T.card := card_sdiff_add_card_eq_card sw
      unfold M width at lo
      linarith only [e,d,small,h,lo,pa,ab,Nat.zero_le (q*a)]
    obtain ⟨U,su,small,D,L,bd,short,old⟩ :=
      ih R (Finset.ssubset_iff_subset_ne.mpr ⟨sr,fun e => by have := congrArg Finset.card e; omega⟩) (sr.trans sub)
    let J := lists P T a
    have jj (x : V) (hx : x ∈ S) : (J x).card ≤ 2*M*q := short_lists P sub hx hi pa
    refine ⟨U,su.trans sr,small,fun x => J x ∪ D x,2*M*q+L,?_,?_,?_⟩
    · have z : (2*M*q+L)^2*b ≤ 2*(2*M*q)^2*b + 2*L^2*b := by
        apply le_trans (Nat.mul_le_mul_right b (show (2*M*q+L)^2 ≤ 2*(2*M*q)^2+2*L^2 by
          have t := sq_nonneg ((2:ℤ)*M*q-L)
          exact_mod_cast (show ((2:ℤ)*M*q+L)^2 ≤ 2*(2*M*q)^2+2*L^2 by linarith))) (by ring_nf; exact le_rfl)
      change L^2*b ≤ 16*(M*q)^2*R.card at bd
      change _ ≤ 16*(M*q)^2*T.card
      linarith only [z,bd,Nat.mul_le_mul_left ((M*q)^2) half,
        Nat.mul_le_mul_left ((M*q)^2) (ab.trans aT)]
    · exact fun x hx => (card_union_le _ _).trans (Nat.add_le_add (jj x hx) (short x hx))
    let f (x y : V) := x ≠ y ∧ c x y ∈ B ∧ c x y ∉ J x
    have hsa : a*s ≤ 2*A := by
      have := aT.trans ((card_le_card sub).trans cap)
      unfold s
      rw [mul_add,mul_one]
      have := Nat.mul_div_le A a
      omega
    have h := unlisted H P sub sw (fun _ h => (mem_sel.mp (mem_sdiff.mp h).1).2) hi ab ha lim
      (fun v h => le_of_not_gt fun e => (mem_sdiff.mp h).2 (mem_sel.mpr ⟨sw h,e⟩))
    have inc : 8*T.card*(∑ x ∈ S, count W (f x)) ≤ penalty q*(A*S.card) := by
      calc
        _ ≤ 8*(2*M*a)*(S.card*(2*M*(q+5)*s)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) h
        _ = 32*M^2*(q+5)*(a*s)*S.card := by ring
        _ ≤ 32*M^2*M*(2*A)*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (by unfold M width; omega)) hsa)
        _ ≤ _ := by
          change _ ≤ 100*M^3*(A*S.card)
          linarith only [Nat.zero_le (M^3*A*S.card)]
    have hsub (x : V) : sel (T \ U) (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ J x ∪ D x) ⊆
        sel W (f x) ∪ sel (R \ U) (fun y => x ≠ y ∧ c x y ∈ B ∧ c x y ∉ D x) := by
      intro y hy
      obtain ⟨u,ne,col,no⟩ := mem_sel.mp hy
      obtain ⟨ty,nu⟩ := mem_sdiff.mp u
      by_cases w : y ∈ W
      · exact mem_union_left _ (mem_sel.mpr ⟨w,ne,col,fun e => no (mem_union_left _ e)⟩)
      exact mem_union_right _ (mem_sel.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ty,w⟩,nu⟩,
        ne,col,fun e => no (mem_union_right _ e)⟩)
    have e := sum_le_sum (s := S) (fun x _ => (card_le_card (hsub x)).trans (card_union_le _ _))
    rw [sum_add_distrib] at e
    exact (Nat.mul_le_mul_left _ e).trans
      (potential _ _ _ _ _ _ _ H.pos half (ab.trans aT) old inc)
end Rainbow.Gem
