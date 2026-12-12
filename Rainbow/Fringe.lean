import Rainbow.Flowers

/-!
# Extending an embedded base by trees

The base can be any oriented presentation. One layer
supplies each fresh vertex, including an isolated vertex starting a new
tree. The insertion and orientation arguments extend those of
Rainbow.Embed and Rainbow.EmbedGraph to a banned colour.
-/

namespace Rainbow
open Finset
variable {W : Type*} {V C : Type} [DecidableEq W]
  {X R : Finset W} {E D : Finset (W × W)}
  {S : Finset V} {c : V → V → C} {h b : ℕ} {B : Finset C}

theorem ForestOver.bounds (p : ForestOver R D X E)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) :
    E.card ≤ D.card+X.card ∧ ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X := by
  induction p with
  | start => exact ⟨Nat.le_add_right _ _,ends⟩
  | @isolated X E _ u fresh ih =>
    rw [card_insert_of_not_mem fresh]
    refine ⟨by have := ih.1; omega, fun e he => ?_⟩
    exact ⟨mem_insert_of_mem (ih.2 e he).1,mem_insert_of_mem (ih.2 e he).2⟩
  | @leaf X E _ x u parent fresh ih =>
    rw [card_insert_of_not_mem fresh]
    refine ⟨(card_insert_le _ _).trans (by have := ih.1; omega),fun e he => ?_⟩
    rcases mem_insert.mp he with rfl | old
    · exact ⟨mem_insert_of_mem parent,mem_insert_self ..⟩
    · exact ⟨mem_insert_of_mem (ih.2 e old).1,mem_insert_of_mem (ih.2 e old).2⟩

theorem ForestOver.orient (p : ForestOver R D X E)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) (ori : Graph.Oriented D) :
    Graph.Oriented E := by
  induction p with
  | start => exact ori
  | isolated _ _ ih => exact ih
  | @leaf X E old x u parent fresh ih =>
    have prev := (old.bounds ends).2
    intro a b hab hba
    rcases mem_insert.mp hab with m | ho <;> rcases mem_insert.mp hba with n | ko
    · simp only [Prod.mk.injEq] at m n
      exact fresh ((n.1.symm.trans m.2) ▸ parent)
    · have eq : b = u := congrArg Prod.snd m
      exact fresh (eq ▸ (prev _ ko).1)
    · have eq : a = u := congrArg Prod.snd n
      exact fresh (eq ▸ (prev _ ho).1)
    · exact ih a b ho ko

private theorem fringe_insert {I J : Type*} [DecidableEq I] [DecidableEq J]
    {f g : I → J} {s : Finset I} {i : I}
    (old : Set.InjOn f ↑s) (agree : ∀ x ∈ s, g x = f x) (new : g i ∉ s.image f) :
    Set.InjOn g ↑(insert i s) := by
  intro x hx y hy eq
  rcases mem_insert.mp hx with rfl | ox <;> rcases mem_insert.mp hy with rfl | oy
  · rfl
  · exact (new (mem_image.mpr ⟨y,oy,(agree y oy).symm.trans eq.symm⟩)).elim
  · exact (new (mem_image.mpr ⟨x,ox,(agree x ox).symm.trans eq⟩)).elim
  · rw [agree x ox,agree y oy] at eq
    exact old ox oy eq

variable [DecidableEq V]

private theorem fringe_vertex {u : W} {y : V} {f : W → V}
    (fresh : u ∉ X) (inside : ∀ x ∈ X, f x ∈ S) (vf : Set.InjOn f ↑X)
    (hy : y ∈ S) (free : y ∉ X.image f) :
    ∃ g : W → V, (∀ x ∈ X, g x = f x) ∧ g u = y ∧
      (∀ x ∈ insert u X, g x ∈ S) ∧ Set.InjOn g ↑(insert u X) := by
  let g := Function.update f u y
  have same : ∀ x ∈ X, g x = f x :=
    fun x hx => Function.update_of_ne (show x ≠ u from fun eq => fresh (eq ▸ hx)) _ _
  have read : g u = y := Function.update_self ..
  refine ⟨g,same,read,?_,fringe_insert vf same (read.symm ▸ free)⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | old
  · rwa [read]
  · rw [same _ old]
    exact inside _ old

variable [DecidableEq C] {o : C}
open Rainbow.Union

theorem fringe_layers (p : ForestOver R D X E)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R)
    (base : Planted c (layer c h S h) o R D) (seed : (layer c h S h).Nonempty)
    (j : ℕ) (size : j + 2*X.card + D.card + 1 ≤ h) : Planted c (layer c h S j) o X E := by
  induction p generalizing j with
  | start =>
    obtain ⟨f,loc,vf,ef,ok⟩ := base
    exact ⟨f,fun x hx => layer_nested c h S (by omega : j ≤ h) (loc x hx),vf,ef,ok⟩
  | @isolated X E old u fresh ih =>
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,loc,vf,ef,ok⟩ := ih (j+1) (by omega)
    obtain ⟨v,hv⟩ := seed
    have vs := layer_nested c h S (by omega : j+1 ≤ h) hv
    obtain ⟨y,hy,free,_⟩ := layer_next vs (X.image f) ∅
      (card_image_le.trans (by omega)) (by simp)
    obtain ⟨g,same,_,inside,vg⟩ := fringe_vertex fresh
      (fun x hx => layer_nested c h S (Nat.le_succ j) (loc x hx)) vf hy free
    have prev := (old.bounds ends).2
    exact ⟨g,inside,vg,ef.congr (fun e he => (tint_eq prev same e he).symm),
      fun e he => (tint_eq prev same e he).trans_ne (ok e he)⟩
  | @leaf X E old x u parent fresh ih =>
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,loc,vf,ef,ok⟩ := ih (j+1) (by omega)
    obtain ⟨few,prev⟩ := old.bounds ends
    obtain ⟨y,hy,free,safe⟩ := layer_next (loc x parent) (X.image f) (insert o (E.image (tint c f)))
      (card_image_le.trans (by omega)) ((card_insert_le _ _).trans
        (show (E.image (tint c f)).card+1 ≤ h by have u := card_image_le (f := tint c f) (s := E);omega))
    obtain ⟨g,same,read,inside,vg⟩ := fringe_vertex fresh
      (fun z hz => layer_nested c h S (Nat.le_succ j) (loc z hz)) vf hy free
    have freshInk : tint c g (x,u) ∉ insert o (E.image (tint c f)) := by
      change c (g x) (g u) ∉ _
      rwa [same _ parent,read]
    refine ⟨g,inside,vg,fringe_insert ef (tint_eq prev same)
      (fun a => freshInk (mem_insert_of_mem a)),?_⟩
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact fun t => freshInk (mem_insert.mpr (.inl t))
    exact (tint_eq prev same e he).trans_ne (ok e he)


end Rainbow

namespace Rainbow.Union
open Finset
variable {W : Type*} [DecidableEq W] {R X : Finset W} {D E : Finset (W × W)} {mid : Bool}

theorem Robust.forest (p : Robust mid R (draw D)) (g : ForestOver R D X E)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) (ori : Graph.Oriented D) :
    Robust mid X (draw E) := by
  obtain ⟨r,p⟩ := p
  let h := 2*X.card+D.card+3
  have hh : 3 ≤ h := by unfold h;omega
  refine ⟨r+h*(40*h^2),?_⟩
  intro V C _ _ _ c S B b A H w o off big
  let T := layer c h S h
  have sub : T ⊆ S := layer_sub ..
  let d := h*(40*h^2)
  have cost' : (mass c S B:ℝ) ≤ mass c T B + (d:ℝ)*b^2 := by
    have q : mass c S B ≤ mass c T B + d*b^2 := by
      simpa only [d,T,mul_assoc] using layer_mass (peel H hh) h
    exact_mod_cast q
  have large : (r:ℝ)*cost T.card b A < mass c T B := by
    change ((r+d:ℕ):ℝ)*_ < _ at big
    rw [Nat.cast_add] at big
    linarith only [big,cost',mul_le_mul_of_nonneg_left (cost_sub sub b A) (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left (cost_base S.card b A) (Nat.cast_nonneg d)]
  have seed : T.Nonempty := by
    have pos := (mul_nonneg (Nat.cast_nonneg _) (cost_nonneg ..)).trans_lt large
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no] at pos
    simp [mass,pairs] at pos
  have base := (planted_iff ends ori H.sym).mpr
    (p (H.sub sub Subset.rfl) (w.sub (card_le_card sub)) o off large)
  apply (planted_iff (g.bounds ends).2 (g.orient ends ori) H.sym).mp
  exact fringe_layers g ends base seed 0 (by unfold h;omega)

theorem Matched.forest (p : Matched mid R (draw D)) (g : ForestOver R D X E)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) (ori : Graph.Oriented D) :
    Matched mid X (draw E) := by
  refine ⟨p.1.forest g ends ori,p.2.up ⟨id,fun _ h => g.mono.1 h,fun _ _ _ _ e => e,?_⟩⟩
  intro x _ y _ h
  exact h.imp (fun v => g.mono.2 v) (fun v => g.mono.2 v)

end Rainbow.Union
