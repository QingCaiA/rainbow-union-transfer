import Rainbow.Frame
/-! Extract many equally long rows of selected incidences. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}
variable [Fintype C] {r : V → C} {a : ℕ}
variable {E : Finset (V × V)} {F : Frame c S T B b A a s o} {d : ℕ} {e f : V × V}

/-- Selected incidences. The first coordinate is a star centre. -/
structure Grid (F : Frame c S T B b A a s o) (W : Finset V) (r : V → C)
    (E : Finset (V × V)) (d : ℕ) : Prop where
  sub : W ⊆ T
  big : ∀ w ∈ W, Star c T (50000*a) w (r w)
  good : ∀ e ∈ E, e.1 ∈ W ∧ F.Good e.1 e.2
  rows : ∀ w ∈ W, count E (fun e => e.1 = w) ≤ d
  size : 1000000*a*d ≤ E.card
  wide : 10000000000*s ≤ d

lemma select_grid (F : Frame c S T B b A a s o)
    (high : ∀ w ∈ T, 20000000000*s < (nbr c T B w).card) :
    ∃ W r E d, Grid F W r E d := by
  let U := Bright c T (50000*a)
  have su : U ⊆ T := fun _ h => (mem_sel.mp h).1
  have un : 2000000*a ≤ U.card := by
    have h := bright_size F.H.sym F.P F.sub F.lim (50000*a)
    change T.card ≤ U.card + _ at h
    have := F.ab
    have := F.lo
    have := F.pos
    omega
  obtain ⟨z,_⟩ := card_pos.mp (lt_of_lt_of_le (Nat.mul_pos (by decide) F.pos) un)
  have ex (w : V) (hw : w ∈ U) : ∃ i, Star c T (50000*a) w i := (mem_sel.mp hw).2
  let r' := fun w => if h : w ∈ U then (ex w h).choose else c z z
  have big : ∀ w ∈ U, Star c T (50000*a) w (r' w) := fun w hw => by
    simpa only [r',dif_pos hw] using (ex w hw).choose_spec
  let W := sel U (fun w => F.toll w ≤ 1000000*s)
  have sw : W ⊆ U := fun _ h => (mem_sel.mp h).1
  have wn : 1000000*a ≤ W.card := by
    have cost : (U \ W).card*(1000000*s) ≤ T.card*(3500*s) := by
      refine le_trans (below (U \ W) _ (f := F.toll) ?_)
        ((sum_le_sum_of_subset sdiff_subset).trans (F.total su big))
      intro w hw
      obtain ⟨u,v⟩ := mem_sdiff.mp hw
      exact (not_le.mp (fun h => v (mem_sel.mpr ⟨u,h⟩))).le
    have sm : (U \ W).card ≤ 70000*a := by
      apply Nat.le_of_mul_le_mul_right _ F.sp
      linarith only [cost,Nat.mul_le_mul_right s F.hi]
    have := card_sdiff_add_card_eq_card sw
    omega
  let d := 10000000000*s
  have pick (w : V) (hw : w ∈ W) : ∃ Y ⊆ sel T (F.Good w), Y.card = d := by
    apply exists_subset_card_eq
    have h := high w (su (sw hw))
    have m := F.enough (su (sw hw))
    have u := (mem_sel.mp hw).2
    change d ≤ count T (F.Good w)
    dsimp [d]
    omega
  let Y (w : V) := if h : w ∈ W then (pick w h).choose else ∅
  have ok (w : V) (hw : w ∈ W) : Y w ⊆ sel T (F.Good w) ∧ (Y w).card = d := by
    simpa only [Y,dif_pos hw] using (pick w hw).choose_spec
  let E := (W ×ˢ T).filter fun e => e.2 ∈ Y e.1
  have good (e : V × V) (he : e ∈ E) : e.1 ∈ W ∧ F.Good e.1 e.2 := by
    obtain ⟨a',y⟩ := mem_filter.mp he
    have u := (mem_product.mp a').1
    exact ⟨u,(mem_sel.mp ((ok _ u).1 y)).2⟩
  refine ⟨W,r',E,d,sw.trans su,fun w h => big w (sw h),good,?_,?_,le_rfl⟩
  · intro w hw
    rw [← (ok w hw).2]
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨ee,eq⟩ := mem_sel.mp he
      rw [← eq]
      exact (mem_filter.mp ee).2
    · intro e he f hf eq
      exact Prod.ext ((mem_sel.mp he).2.trans (mem_sel.mp hf).2.symm) eq
  · apply le_trans (Nat.mul_le_mul_right d wn)
    unfold E
    rw [card_filter,sum_product]
    apply below
    intro w hw
    have sub : Y w ⊆ T := fun _ h => (mem_sel.mp ((ok w hw).1 h)).1
    rw [← (ok w hw).2]
    apply le_trans (b := ∑ _y ∈ Y w, (1 : ℕ)) (by simp)
    apply le_trans _ (sum_le_sum_of_subset (f := fun y => if y ∈ Y w then (1 : ℕ) else 0) sub)
    exact sum_le_sum fun y hy => by simp [hy]

namespace Grid
variable (G : Grid F W r E d)
include G
lemma left (he : e ∈ E) : e.1 ∈ T := G.sub (G.good e he).1
lemma tip (he : e ∈ E) : e.2 ∈ nbr c T B e.1 := (G.good e he).2.1
lemma right (he : e ∈ E) : e.2 ∈ T := (mem_nbr.mp (G.tip he)).1
lemma apart (he : e ∈ E) : e.1 ≠ e.2 := (mem_nbr.mp (G.tip he)).2.1
lemma color (he : e ∈ E) : c e.2 e.1 ∈ B := by
  rw [F.H.sym]; exact (mem_nbr.mp (G.tip he)).2.2
lemma red (he : e ∈ E) : r e.1 ∉ B :=
  F.nr (G.left he) (G.big _ (G.good e he).1)
lemma light (he : e ∈ E) (j : C) : (nbr c T {j} e.2).card ≤ 10*a :=
  le_of_not_gt fun h => (G.good e he).2.2.2.2.2 (mem_sel.mpr ⟨G.right he,j,h⟩)

lemma columns (hx : x ∈ T) : count E (fun e => e.2 = x) ≤ 24*b := by
  apply le_trans _ (small_row F.H F.P F.out (F.sub hx))
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨ee,eq⟩ := mem_sel.mp he
    rw [← eq]
    exact mem_nbr.mpr ⟨F.sub (G.left ee),(G.apart ee).symm,G.color ee⟩
  · intro e he f hf eq
    exact Prod.ext eq ((mem_sel.mp he).2.trans (mem_sel.mp hf).2.symm)

lemma lift_left (p : V → Prop) :
    count E (fun e => p e.1) ≤ count W p * d := by
  apply by_label E (sel W p) _ Prod.fst _ (fun e he h => mem_sel.mpr ⟨(G.good e he).1,h⟩)
  intro w hw
  exact (smaller (fun _ _ h => h.2)).trans (G.rows _ (mem_sel.mp hw).1)

lemma lift_right (p : V → Prop) :
    count E (fun e => p e.2) ≤ count T p * (24*b) := by
  apply by_label E (sel T p) _ Prod.snd _ (fun _ he h => mem_sel.mpr ⟨G.right he,h⟩)
  intro w hw
  exact (smaller (fun _ _ h => h.2)).trans (G.columns (mem_sel.mp hw).1)

lemma repeat_color (j : C) : count E (fun e => c e.2 e.1 = j) ≤ 20000000*a*s := by
  by_cases h : j ∈ F.common
  · have emp : sel E (fun e => c e.2 e.1 = j) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨ee,eq⟩ := mem_sel.mp he
      exact (G.good e ee).2.2.2.1 (eq.symm ▸ h)
    rw [count,emp,card_empty]; omega
  have few : count T (fun x => j ∈ F.D x) ≤ s := le_of_not_gt (mt mem_pop.mpr h)
  apply le_trans _ (Nat.mul_le_mul_right s F.hi)
  apply le_trans _ (Nat.mul_le_mul_left T.card few)
  apply by_label E T _ Prod.fst _ (fun _ he _ => G.left he)
  intro w _
  apply card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨ee,eq,_⟩ := mem_sel.mp he
    exact mem_sel.mpr ⟨G.right ee,eq ▸ (G.good e ee).2.2.1⟩
  · intro e he f hf eq
    exact Prod.ext ((mem_sel.mp he).2.2.trans (mem_sel.mp hf).2.2.symm) eq
end Grid
end Rainbow.Book
