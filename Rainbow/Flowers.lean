import Rainbow.Bouquet
import Rainbow.Thresholds
/-! A rooted flower at every one of an arbitrary set of isolated vertices. -/
open Finset
namespace Rainbow.Union
open Layer
variable {W : Type*} [DecidableEq W] {V C : Type} [DecidableEq V] [DecidableEq C]
    {X R : Finset W} {D E : Finset (W × W)} {l h : ℕ}
    {a : ℕ → W} {S : Finset V} {c : V → V → C} {o : C}

/-- Forget orientation. -/
def draw (E : Finset (W × W)) (x y : W) := (x,y) ∈ E ∨ (y,x) ∈ E

omit [DecidableEq W] in
theorem cover_draw (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X) : Graph.Covers (draw E) X E := by
  intro x y
  refine ⟨fun t => ⟨?_,?_,t⟩,fun t => t.2.2⟩
  · exact t.elim (fun h => (ends _ h).1) (fun h => (ends _ h).2)
  · exact t.elim (fun h => (ends _ h).2) (fun h => (ends _ h).1)

def Planted (c : V → V → C) (S : Finset V) (o : C) (X : Finset W) (E : Finset (W × W)) :=
  ∃ f : W → V, (∀ x ∈ X, f x ∈ S) ∧ Set.InjOn f ↑X ∧ Set.InjOn (tint c f) ↑E ∧
    ∀ e ∈ E, tint c f e ≠ o

omit [DecidableEq W] [DecidableEq V] [DecidableEq C] in
theorem planted_iff (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X) (ori : Graph.Oriented E)
    (sym : ∀ x y, c x y = c y x) :
    Planted c S o X E ↔ Safe c S {o} X (draw E) := by
  constructor
  · rintro ⟨f,m,i,e,d⟩
    refine ⟨f,m,i,?_,?_⟩
    · rintro x _ y _ (g|g) h
      · exact d (x,y) g (mem_singleton.mp h)
      · exact d (y,x) g ((sym _ _).trans (mem_singleton.mp h))
    rintro x _ y _ (g|g) u _ v _ (k|k) eq
    · exact .inl (Prod.mk.inj (e g k eq))
    · exact .inr (Prod.mk.inj (e g k (eq.trans (sym _ _))))
    · exact .inr (Prod.mk.inj (e g k ((sym _ _).trans eq))).symm
    · exact .inl (Prod.mk.inj (e g k ((sym _ _).trans (eq.trans (sym _ _))))).symm
  rintro ⟨f,m,i,d,e⟩
  refine ⟨f,m,i,?_,fun p h t => d _ (ends p h).1 _ (ends p h).2 (.inl h) (mem_singleton.mpr t)⟩
  rintro ⟨x,y⟩ a ⟨u,v⟩ b g
  rcases e _ (ends _ a).1 _ (ends _ a).2 (.inl a) _ (ends _ b).1 _ (ends _ b).2
      (.inl b) g with k|k
  · exact Prod.ext k.1 k.2
  · change x = v ∧ y = u at k
    obtain ⟨rfl,rfl⟩ := k
    exact (ori x y a b).elim

theorem clean_petal (hl : 3 ≤ l) (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
    (root : a 0 ∈ X) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X)
    (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X)
    (nv : X.card ≤ h) (ne : E.card ≤ h) (nl : l ≤ h) {f : W → V}
    (inside : ∀ x ∈ X, f x ∈ S) (vf : Set.InjOn f ↑X) (ef : Set.InjOn (tint c f) ↑E)
    (old : ∀ e ∈ E, tint c f e ≠ o)
    (supply : RootSupply c S (f (a 0)) (h+1)) :
    ∃ g : W → V, (∀ x ∈ X, g x = f x) ∧ (∀ x ∈ X ∪ (range l).image a, g x ∈ S) ∧
      Set.InjOn g ↑(X ∪ (range l).image a) ∧ Set.InjOn (tint c g) ↑(E ∪ ringEdges l a) ∧
      ∀ e ∈ E ∪ ringEdges l a, tint c g e ≠ o := by
  have unocc : f (a 0) ∉ (X.erase (a 0)).image f := by
    intro bad
    obtain ⟨x,hx,eq⟩ := mem_image.mp bad
    exact (mem_erase.mp hx).1 (vf (mem_erase.mp hx).2 root eq)
  obtain ⟨v, v0, vc, vi, ei, mem⟩ := supply _ (insert o (E.image (tint c f)))
    (card_image_le.trans ((card_le_card (erase_subset ..)).trans (nv.trans (by omega))))
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ne) _))
    unocc l hl (by omega)
  obtain ⟨g, agree, read⟩ := glue_maps hl cl inj fresh vc v0
  refine ⟨g, agree, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with ho | hn
    · rw [agree _ ho]
      exact inside x ho
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    rw [read i (mem_range.mp hi).le]
    exact (mem_sdiff.mp (mem i (mem_range.mp hi)).1).1
  · refine glue_injection vf agree vi (fun i hi => read i hi.le) ?_
    intro x hx i hi eq
    by_cases hx0 : x = a 0
    · rw [hx0, ← v0] at eq
      exact hx0.trans (congrArg a (vi (mem_range.mpr (by omega)) (mem_range.mpr hi) eq))
    exact ((mem_sdiff.mp (mem i hi).1).2
      (mem_image.mpr ⟨x, mem_erase.mpr ⟨hx0,hx⟩, eq⟩)).elim
  · refine glue_injection ef (tint_eq ends agree) ei ?_ ?_
    · intro i hi
      change c (g (a i)) (g (a (i+1))) = c (v i) (v (i+1))
      rw [read i hi.le, read (i+1) hi]
    · intro e he i hi eq
      exact ((mem i hi).2 (mem_insert_of_mem (mem_image.mpr ⟨e,he,eq⟩))).elim
  intro e he eq
  rcases mem_union.mp he with he|he
  · rw [tint_eq ends agree e he] at eq
    exact old _ he eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have r := mem_range.mp hi
  change c (g (a i)) (g (a (i+1))) = o at eq
  rw [read i r.le,read (i+1) r] at eq
  exact (mem i r).2 (mem_insert.mpr (.inl eq))

/-- Arbitrary prescribed images of the base graph, simultaneously retained. -/
theorem clean_bouquets (p : Bouquets R D X E)
    (bound : D.card ≤ 2*R.card) (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R)
    {f : W → V} (inside : ∀ x ∈ R, f x ∈ S) (vf : Set.InjOn f ↑R)
    (ef : Set.InjOn (tint c f) ↑D) (old : ∀ e ∈ D, tint c f e ≠ o)
    (supply : ∀ x ∈ R, RootSupply c S (f x) (h+1))
    (size : X.card*2 ≤ h) :
    ∃ g : W → V, (∀ x ∈ R, g x = f x) ∧ (∀ x ∈ X, g x ∈ S) ∧
      Set.InjOn g ↑X ∧ Set.InjOn (tint c g) ↑E ∧ ∀ e ∈ E, tint c g e ≠ o := by
  induction p with
  | start => exact ⟨f,fun _ _ => rfl,inside,vf,ef,old⟩
  | @add X E old l hl a cl inj root fresh ih =>
    have eq := petal_card hl inj (old.mono.1 root) fresh
    have nr : 0 < X.card := card_pos.mpr ⟨_,old.mono.1 root⟩
    obtain ⟨g,agree,loc,vg,eg,live⟩ := ih (by omega)
    obtain ⟨few,prev⟩ := old.info bound ends
    have good : RootSupply c S (g (a 0)) (h+1) := by
      rw [agree _ root]
      exact supply _ root
    obtain ⟨k,same,new,vk,ek,ok⟩ := clean_petal hl cl inj (old.mono.1 root) fresh prev
      (by omega) (by omega) (by omega) loc vg eg live good
    exact ⟨k,fun x hx => (same x (old.mono.1 hx)).trans (agree x hx),new,vk,ek,ok⟩


theorem rooted_supply {B : Finset C} {b A : ℕ} (H : Caps c S B b A)
    (w : Window false S.card b A) (hh : 3 ≤ h)
    (large : ((quadratic (rootRate (h+1)) + logarithmic (rootRate (h+1)) + 2*h : ℕ):ℝ)*
      cost S.card b A < mass c S B) :
    h < (abundant c S (h+1)).card := by
  by_contra! le
  let T := S \ abundant c S (h+1)
  have sub : T ⊆ S := sdiff_subset
  have bad (x) (hx : x ∈ T) (p : RootSupply c T x (h+1)) : False :=
    (mem_sdiff.mp hx).2 (mem_abundant.mpr ⟨sub hx,supply_mono p sub⟩)
  have z := no_roots (H.sub sub Subset.rfl) (by omega) bad w.ba (w.sub (card_le_card sub)).room
  have drop : mass c S B ≤ mass c T B + 2*h*b^2 := by
    have u := remove_loss H S Subset.rfl (abundant c S (h+1)) ∅
    rw [sdiff_empty,card_empty,mul_zero,zero_mul,add_zero] at u
    apply u.trans
    rw [mul_assoc 2,mul_assoc 2]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul le (w.size H.pos))) _
  have d : (mass c S B:ℝ) ≤ mass c T B + 2*(h:ℝ)*b^2 := by exact_mod_cast drop
  let i := quadratic (rootRate (h+1))
  let j := logarithmic (rootRate (h+1))
  have co : (mass c T B:ℝ) ≤ ((i+j:ℕ):ℝ)*cost S.card b A := by
    apply z.trans
    push_cast
    rw [add_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (cost_base ..) (Nat.cast_nonneg _)
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (le_add_of_nonneg_left (sq_nonneg (b:ℝ))).trans (cost_sub sub b A)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at large
  linarith only [d,co,large,mul_le_mul_of_nonneg_left (cost_base S.card b A) (Nat.cast_nonneg h)]

theorem flower_robust (p : Bouquets R ∅ X E) : Robust false X (draw E) := by
  classical
  let h := X.card*2+3
  refine ⟨quadratic (rootRate (h+1)) + logarithmic (rootRate (h+1)) + 2*h,?_⟩
  intro V C _ _ _ c S B b A H w o _ large
  have m := rooted_supply H w (by unfold h;omega : 3 ≤ h) large
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) m)
  have small : R.card ≤ (abundant c S (h+1)).card :=
    (card_le_card p.mono.1).trans (by unfold h at m ⊢;omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥R)
    (β := ↥(abundant c S (h+1))) (by simpa using small)
  let f (x : W) := if k : x ∈ R then (e ⟨x,k⟩).val else v
  have loc {x : W} (hx : x ∈ R) : f x ∈ abundant c S (h+1) := by
    simpa only [f,dif_pos hx] using (e ⟨x,hx⟩).property
  have inj : Set.InjOn f ↑R := by
    intro x hx y hy eq
    change x ∈ R at hx
    change y ∈ R at hy
    simp only [f,dif_pos hx,dif_pos hy] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  obtain ⟨g,_,inside,vg,eg,ok⟩ := clean_bouquets p (by simp) (by simp) (f := f) (o := o)
    (fun x hx => (mem_abundant.mp (loc hx)).1) inj (by simp) (by simp)
    (fun x hx => (mem_abundant.mp (loc hx)).2) (by unfold h;omega)
  exact (planted_iff (p.info (by simp) (by simp)).2
    (p.oriented (by simp) (by simp) (by simp [Graph.Oriented])) H.sym).mp ⟨g,inside,vg,eg,ok⟩

end Rainbow.Union
