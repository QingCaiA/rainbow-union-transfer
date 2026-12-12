import Rainbow.Transfer
/-! Two sizes of local stars and the edges excluded in selecting a row. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}
variable [Fintype C] {r : V → C} {a : ℕ}

/-- Sizes are measured in units of a. The parameter s covers both
A/a and the square root of b. -/
structure Frame (c : V → V → C) (S T : Finset V) (B : Finset C) (b A a s : ℕ) (o : C) where
  H : Caps c S B b A
  P : Cover c S o 4
  I : Intersect c S o
  out : o ∉ B
  lim : Limited c S o b
  narrow : ∀ x ∈ S, (nbr c S {o} x).card * b ≤ A
  sub : T ⊆ S
  active : ∀ x ∈ T, ∃ i, Star c S b x i
  lo : 10000000*a ≤ T.card
  hi : T.card ≤ 20000000*a
  ab : b ≤ a
  budget : A ≤ a*s
  square : b ≤ s*s

namespace Frame
variable (F : Frame c S T B b A a s o)
include F

lemma pos : 0 < a := F.H.pos.trans F.ab
lemma sp : 0 < s := by have := F.H.pos.trans F.square; by_contra! h; simp [Nat.eq_zero_of_le_zero h] at this

noncomputable def D (x : V) := lists F.P T (50000*a) x
noncomputable def J (x : V) := lists F.P T a x

lemma shortD (hx : x ∈ T) : (F.D x).card ≤ 1600 :=
  short_lists F.P F.sub (F.sub hx) (m := 400) (by have := F.hi; omega)
    (Nat.mul_pos (by decide) F.pos)
lemma shortJ (hx : x ∈ T) : (F.J x).card ≤ 80000000 :=
  short_lists F.P F.sub (F.sub hx) F.hi F.pos

lemma large_cap : A ≤ 50000*a*s :=
  F.budget.trans (Nat.mul_le_mul_right _ (by omega))

lemma nr (hw : w ∈ T) {i : C} (h : Star c T (50000*a) w i) : i ∉ B :=
  not_small F.H (F.sub hw) F.sub (by unfold Star at h; have := F.ab; omega)

lemma exceptions (sw : W ⊆ T) (large : ∀ v ∈ W, Star c T (50000*a) v (r v))
    (hy : y ∈ T) :
    count W (fun v => y ≠ v ∧ c y v ≠ r v ∧ c y v ∉ F.D y) ≤ 300*s := by
  let U := sel W (fun v => y ≠ v ∧ c y v ≠ r v ∧ c y v ∉ F.D y)
  have u : U ⊆ W := fun _ h => (mem_sel.mp h).1
  have g := unlisted F.H F.P F.sub (u.trans (sw.trans F.sub)) (F.sub hy)
    (fun v hv => large v (u hv)) (Nat.mul_pos (by decide) F.pos) F.large_cap
    (fun v hv => (F.lim v hv).trans (F.ab.trans (by omega))) (fun _ h => (mem_sel.mp h).2)
  change U.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ F.pos
  linarith only [g,Nat.mul_le_mul_right s F.hi,Nat.zero_le (a*s)]

lemma dim (hw : w ∈ T) :
    count (nbr c T B w) (fun y => y ∈ Bright c T a ∧ c w y ∉ F.J w) ≤ 20000000*s := by
  let U := sel (nbr c T B w) (fun y => y ∈ Bright c T a ∧ c w y ∉ F.J w)
  have su : U ⊆ T := fun _ h => (mem_nbr.mp (mem_sel.mp h).1).1
  have ex : ∀ y ∈ U, ∃ i, Star c T a y i := fun _ h =>
    (mem_sel.mp (mem_sel.mp h).2.1).2
  let r' := fun y => if h : y ∈ U then (ex y h).choose else c w w
  have hr : ∀ y ∈ U, Star c T a y (r' y) := fun y h => by
    simpa only [r',dif_pos h] using (ex y h).choose_spec
  have g := unlisted F.H F.P F.sub (su.trans F.sub) (F.sub hw) hr F.pos F.budget
    (fun v hv => (F.lim v hv).trans F.ab)     (by
      intro y hy
      obtain ⟨e,_,no⟩ := mem_sel.mp hy
      obtain ⟨ty,wy,col⟩ := mem_nbr.mp e
      have nr := not_small F.H (F.sub ty) F.sub (i := r' y) (by
        have := hr y hy
        unfold Star at this
        have := F.ab
        omega)
      exact ⟨wy,fun h => nr (h ▸ col),no⟩)
  change U.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ F.pos
  linarith only [g,Nat.mul_le_mul_right s F.hi,Nat.zero_le (a*s)]

noncomputable def common := popular T F.D s
noncomputable def lost (w : V) := nbr c T (B ∩ F.common) w
noncomputable def missed (w : V) := sel (nbr c T B w) fun y => c y w ∉ F.D y
noncomputable def toll (w : V) := (F.lost w).card + (F.missed w).card

lemma total (sw : W ⊆ T) (large : ∀ v ∈ W, Star c T (50000*a) v (r v)) :
    (∑ w ∈ W, F.toll w) ≤ T.card*(3500*s) := by
  have p : F.common.card*s ≤ T.card*1600 :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (pop_bound _ _ _ (fun _ h => F.shortD h))
  have cost : (∑ w ∈ W, (F.lost w).card) ≤ 3200*T.card*s := by
    apply le_trans (total_rows F.sub (sw.trans F.sub) (B ∩ F.common))
    apply le_trans (mass_bound c S _ b fun i hi => F.H.small _ (mem_inter.mp hi).1)
    calc
      _ ≤ F.common.card*(2*(s*s)) :=
        Nat.mul_le_mul (card_le_card inter_subset_right) (Nat.mul_le_mul_left _ F.square)
      _ ≤ _ := by linarith only [Nat.mul_le_mul_right s p]
  let R (w y : V) := y ≠ w ∧ c y w ≠ r w ∧ c y w ∉ F.D y
  have m : (∑ w ∈ W, (F.missed w).card) ≤ T.card*(300*s) := by
    apply le_trans (b := ∑ w ∈ W, count T (R w))
    · apply sum_le_sum
      intro w hw
      apply card_le_card
      intro y hy
      obtain ⟨e,h⟩ := mem_sel.mp hy
      obtain ⟨ty,wy,col⟩ := mem_nbr.mp e
      rw [F.H.sym] at col
      exact mem_sel.mpr ⟨ty,wy.symm,fun d => F.nr (sw hw) (large w hw) (d ▸ col),h⟩
    rw [swap_count]
    exact times _ _ fun y hy => F.exceptions sw large hy
  unfold toll
  rw [sum_add_distrib]
  linarith only [cost,m]

def Good (w y : V) := y ∈ nbr c T B w ∧ c y w ∈ F.D y ∧ c y w ∉ F.common ∧
  c w y ∉ F.J w ∧ y ∉ Bright c T a

lemma enough (hw : w ∈ T) :
    (nbr c T B w).card ≤ count T (F.Good w) + F.toll w + 100000000*s := by
  let U := nbr c T B w
  let R := sel U (fun y => y ∈ Bright c T a ∧ c w y ∉ F.J w)
  let L := sel U fun y => c y w ∈ F.D y ∧ c y w ∉ F.common ∧ c w y ∈ F.J w
  have ll : L.card ≤ 80000000*s := by
    apply le_trans _ (Nat.mul_le_mul_right s (F.shortJ hw))
    apply by_label U (F.J w) _ (c w) _ (fun _ _ h => h.2.2)
    intro i _
    by_cases h : i ∈ F.common
    · have emp : sel U (fun y => (c y w ∈ F.D y ∧ c y w ∉ F.common ∧ c w y ∈ F.J w) ∧
          c w y = i) = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨_,⟨_,no,_⟩,e⟩ := mem_sel.mp hy
        rw [F.H.sym y w,e] at no
        contradiction
      rw [count,emp,card_empty]; omega
    apply le_trans _ (le_of_not_gt (mt mem_pop.mpr h))
    apply card_le_card
    intro y hy
    obtain ⟨u,⟨d,_,_⟩,e⟩ := mem_sel.mp hy
    rw [F.H.sym y w,e] at d
    exact mem_sel.mpr ⟨(mem_nbr.mp u).1,d⟩
  have sub : U ⊆ (sel T (F.Good w) ∪ (F.lost w ∪ F.missed w)) ∪ (L ∪ R) := by
    intro y hy
    obtain ⟨ty,wy,col⟩ := mem_nbr.mp hy
    by_cases p : c y w ∈ F.D y
    · by_cases h : c y w ∈ F.common
      · rw [F.H.sym y w] at h
        exact mem_union_left _ (mem_union_right _ (mem_union_left _
          (mem_nbr.mpr ⟨ty,wy,mem_inter.mpr ⟨col,h⟩⟩)))
      by_cases j : c w y ∈ F.J w
      · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hy,p,h,j⟩))
      by_cases e : y ∈ Bright c T a
      · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hy,e,j⟩))
      exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨ty,hy,p,h,j,e⟩))
    exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hy,p⟩)))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    ((card_union_le _ _).trans ((Nat.add_le_add ll (F.dim hw)).trans (by omega)))))
end Frame
end Rainbow.Book
