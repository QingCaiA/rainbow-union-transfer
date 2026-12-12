import Rainbow.Square
import Rainbow.BookGraph
import Mathlib.Data.Finset.Sum

/-! Local colour counts for a two-part construction. On m vertices the
number of colours is bounded by m + floor(m / 2) - 1. Hence any rainbow
subgraph, and every subgraph of it, must satisfy the same edge bound. -/
namespace Rainbow.Gem
open Finset

variable {X Y I V W C : Type*}

/-- A local palette bound on every finite subset of S, including the empty set.
Only off-diagonal entries count. -/
def Thin (c : V → V → C) (S : Finset V) : Prop :=
  ∀ T ⊆ S, ∃ P : Finset C, P.card ≤ T.card + T.card / 2 - 1 ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y ∈ P

variable {c : V → V → C} {S : Finset V}

private theorem at_most_one_vertex (c : V → V → C) {T : Finset V} (h : T.card ≤ 1) :
    ∃ P : Finset C, P.card ≤ T.card + T.card / 2 - 1 ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y ∈ P :=
  ⟨∅,by simp,fun _ hx _ hy ne => (ne (card_le_one.mp h _ hx _ hy)).elim⟩

/-- Pullback to a set of labels. -/
theorem thin_map {h : W → W → C} {T : Finset W} (hc : Thin c S) (f : W → V)
    (maps : ∀ x ∈ T, f x ∈ S) (inj : Set.InjOn f ↑T)
    (eq : ∀ x ∈ T, ∀ y ∈ T, h x y = c (f x) (f y)) : Thin h T := by
  classical
  intro U sub
  have maps' : U.image f ⊆ S := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact maps x (sub hx)
  obtain ⟨P,b,mem⟩ := hc _ maps'
  rw [card_image_of_injOn (inj.mono (coe_subset.mpr sub))] at b
  refine ⟨P,b,?_⟩
  intro x hx y hy ne
  rw [eq _ (sub hx) _ (sub hy)]
  exact mem _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)
    (fun e => ne (inj (sub hx) (sub hy) e))

/-- A new monochromatic star costs at most one new colour. -/
theorem thin_grow [DecidableEq V] {d : V → V → C} {x : V} {i : C}
    (thin : Thin c (S.erase x)) (sc : ∀ u v, d u v = d v u)
    (inside : ∀ y ∈ S.erase x, ∀ z ∈ S.erase x, d y z = c y z)
    (star : ∀ y ∈ S.erase x, d x y = i) : Thin d S := by
  classical
  intro T sub
  have ss : T.erase x ⊆ S.erase x := erase_subset_erase x sub
  obtain ⟨P,b,mem⟩ := thin _ ss
  by_cases has : x ∈ T
  · by_cases sm : T.card ≤ 1
    · exact at_most_one_vertex d sm
    refine ⟨insert i P,?_,?_⟩
    · have a := card_insert_le i P
      have z := card_erase_add_one has
      omega
    intro u hu v hv ne
    by_cases ux : u = x
    · subst u; rw [star _ (ss (mem_erase.mpr ⟨ne.symm,hv⟩))]
      exact mem_insert_self _ _
    have u' := mem_erase.mpr ⟨ux,hu⟩
    by_cases vx : v = x
    · subst v; rw [sc,star _ (ss u')]
      exact mem_insert_self _ _
    have v' := mem_erase.mpr ⟨vx,hv⟩
    rw [inside _ (ss u') _ (ss v')]
    exact mem_insert_of_mem (mem _ u' _ v' ne)
  · rw [erase_eq_of_not_mem has] at b mem ss
    refine ⟨P,b,?_⟩
    intro u hu v hv ne
    rw [inside _ (ss hu) _ (ss hv)]
    exact mem _ hu _ hv ne

section
variable [LinearOrder Y] [LinearOrder I]

/-- Available right vertex labels are all labels in groups meeting the left
side and all but the last label in each other occupied group. -/
private theorem available (A : Finset X) (B : Finset Y) (u : X → I) (v : Y → I) :
    ∃ D : Finset Y,
      D.card ≤ B.card ∧ D.card + (B.image v).card ≤ B.card + A.card ∧
      (∀ x ∈ A, ∀ y ∈ B, u x = v y → y ∈ D) ∧
      (∀ y ∈ B, ∀ z ∈ B, v y = v z → y ≠ z → min y z ∈ D) := by
  classical
  let D := B.filter fun y => v y ∈ A.image u ∨ ∃ z ∈ B, v z = v y ∧ y < z
  have sub : D ⊆ B := filter_subset _ _
  have cover : B.image v ⊆ (B \ D).image v ∪ A.image u := by
    intro i hi
    by_cases left : i ∈ A.image u
    · exact mem_union_right _ left
    obtain ⟨y,hy,hv⟩ := mem_image.mp hi
    let F := B.filter fun z => v z = i
    have pos : F.Nonempty := ⟨y,mem_filter.mpr ⟨hy,hv⟩⟩
    obtain ⟨hm,eq⟩ := mem_filter.mp (max'_mem F pos)
    apply mem_union_left
    refine mem_image.mpr ⟨F.max' pos,mem_sdiff.mpr ⟨hm,?_⟩,eq⟩
    intro bad
    rcases (mem_filter.mp bad).2 with present|⟨z,hz,match',bigger⟩
    · exact left (eq ▸ present)
    exact (not_lt_of_ge (le_max' F z (mem_filter.mpr ⟨hz,match'.trans eq⟩))) bigger
  refine ⟨D,card_le_card sub,?_,?_,?_⟩
  · have bd := (card_le_card cover).trans (card_union_le _ _)
    have bi := card_image_le (f := v) (s := B \ D)
    have ai := card_image_le (f := u) (s := A)
    have eq := card_sdiff_add_card_eq_card sub
    omega
  · intro x hx y hy eq
    exact mem_filter.mpr ⟨hy,.inl (mem_image.mpr ⟨x,hx,eq⟩)⟩
  · intro y hy z hz eq ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [min_eq_left lt.le]
      exact mem_filter.mpr ⟨hy,.inr ⟨z,hz,eq.symm,lt⟩⟩
    · rw [min_eq_right gt.le]
      exact mem_filter.mpr ⟨hz,.inr ⟨y,hy,eq,gt⟩⟩

omit [LinearOrder Y] in
private theorem groups (B : Finset Y) (v : Y → I) :
    ∃ Q : Finset I, Q.card ≤ (B.image v).card - 1 ∧
      ∀ y ∈ B, ∀ z ∈ B, v y ≠ v z → min (v y) (v z) ∈ Q := by
  let F := B.image v
  rcases F.eq_empty_or_nonempty with eq|pos
  · refine ⟨∅,by simp,?_⟩
    intro y hy
    have : v y ∈ F := mem_image_of_mem v hy
    rw [eq] at this
    exact (not_mem_empty _ this).elim
  refine ⟨F.erase (F.max' pos),le_of_eq (card_erase_of_mem (max'_mem _ _)),?_⟩
  intro y hy z hz ne
  have a : v y ∈ F := mem_image_of_mem v hy
  have b : v z ∈ F := mem_image_of_mem v hz
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [min_eq_left lt.le]
    exact mem_erase.mpr ⟨(lt_of_lt_of_le lt (le_max' _ _ b)).ne,a⟩
  · rw [min_eq_right gt.le]
    exact mem_erase.mpr ⟨(lt_of_lt_of_le gt (le_max' _ _ a)).ne,b⟩

/-- The two-part colouring is sparse on every subset. No injectivity is
assumed for any of the label functions, and no quotas enter this lemma. -/
theorem thin_paint (c : X ⊕ Y → X ⊕ Y → C) (p : X → C) (d : Y → C)
    (u : X → I) (v : Y → I) (q : I → C) (sc : ∀ x y, c x y = c y x)
    (left : ∀ x z, c (.inl x) (.inl z) = p x ∨ c (.inl x) (.inl z) = p z)
    (cross : ∀ x y, c (.inl x) (.inr y) = p x ∨ (u x = v y ∧ c (.inl x) (.inr y) = d y))
    (right : ∀ y z, c (.inr y) (.inr z) =
      if v y = v z then d (min y z) else q (min (v y) (v z)))
    (S : Finset (X ⊕ Y)) : Thin c S := by
  classical
  intro T _
  by_cases sm : T.card ≤ 1
  · exact at_most_one_vertex c sm
  let A := T.toLeft
  let B := T.toRight
  have size : A.card + B.card = T.card := card_toLeft_add_card_toRight
  obtain ⟨D,db,da,d₁,d₂⟩ := available A B u v
  obtain ⟨Q,qb,q₁⟩ := groups B v
  let P := A.image p ∪ D.image d ∪ Q.image q
  have pm {x} (hx : x ∈ A) : p x ∈ P :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem p hx))
  have dm {y} (hy : y ∈ D) : d y ∈ P :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem d hy))
  have cm (x) (hx : .inl x ∈ T) (y) (hy : .inr y ∈ T) :
      c (.inl x) (.inr y) ∈ P := by
    rcases cross x y with e|⟨e,h⟩
    · rw [e]; exact pm (mem_toLeft.mpr hx)
    · rw [h]; exact dm (d₁ x (mem_toLeft.mpr hx) y (mem_toRight.mpr hy) e)
  refine ⟨P,?_,?_⟩
  · have pa : (A.image p).card ≤ A.card := card_image_le
    have pd : (D.image d).card ≤ D.card := card_image_le
    have pq : (Q.image q).card ≤ Q.card := card_image_le
    have pv : (B.image v).card ≤ B.card := card_image_le
    have ap := card_union_le (A.image p) (D.image d)
    have cp : P.card ≤ (A.image p ∪ D.image d).card + (Q.image q).card := card_union_le _ _
    omega
  rintro (x|y) hx (w|z) hz ne
  · rcases left x w with h|h
    · rw [h]; exact pm (mem_toLeft.mpr hx)
    · rw [h]; exact pm (mem_toLeft.mpr hz)
  · exact cm x hx z hz
  · rw [sc]; exact cm w hz y hx
  · rw [right]
    split
    next e =>
      exact dm (d₂ y (mem_toRight.mpr hx) z (mem_toRight.mpr hz) e
        (fun h => ne (congrArg Sum.inr h)))
    next e =>
      exact mem_union_right _ (mem_image_of_mem q
        (q₁ y (mem_toRight.mpr hx) z (mem_toRight.mpr hz) e))

end

/-- Any collection of oriented edges in any part of a rainbow pattern
must meet the same numerical sparsity constraint. -/
theorem edge_bound [Fintype V] (hc : Thin c univ) {G : W → W → Prop} {T : Finset W}
    (hit : Graph.Copy c T G) (U : Finset W) (sub : U ⊆ T) (E : Finset (W × W))
    (ori : Graph.Oriented E) (edges : ∀ i j, (i,j) ∈ E → i ∈ U ∧ j ∈ U ∧ G i j) :
    E.card ≤ U.card + U.card / 2 - 1 := by
  classical
  obtain ⟨f,inj,prop⟩ := hit
  obtain ⟨P,pb,mem⟩ := hc (U.image f) (subset_univ _)
  rw [card_image_of_injOn (inj.mono (coe_subset.mpr sub))] at pb
  apply le_trans _ pb
  let g : W × W → C := fun e => c (f e.1) (f e.2)
  have good : Set.InjOn g ↑E := by
    rintro ⟨x,y⟩ hxy ⟨a,b⟩ hab eq
    obtain ⟨hx,hy,e⟩ := edges x y hxy
    obtain ⟨ha,hb,s⟩ := edges a b hab
    rcases prop x (sub hx) y (sub hy) e a (sub ha) b (sub hb) s eq with k|⟨rfl,rfl⟩
    · exact Prod.ext k.1 k.2
    · exact (ori x y hxy hab).elim
  rw [← card_image_of_injOn good]
  apply card_le_card
  intro col hcol
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hcol
  obtain ⟨hx,hy,_⟩ := edges x y hxy
  apply mem _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)
  intro eq
  have e := inj (sub hx) (sub hy) eq
  subst y
  exact ori x x hxy hxy

/-- Six colours at most on any five vertices exclude the seven-edge gem. -/
theorem no_gem [Fintype V] (hc : Thin c univ) : ¬ Graph.Copy c univ (square 5) := by
  let E : Finset (Fin 5 × Fin 5) := {(0,1),(1,2),(2,3),(3,4),(0,2),(1,3),(2,4)}
  have ori : Graph.Oriented E := by unfold Graph.Oriented; decide
  have e : ∀ i j, (i,j) ∈ E → i ∈ univ ∧ j ∈ univ ∧ square 5 i j := by
    unfold square
    decide
  intro hit
  have b := edge_bound hc hit univ (subset_refl _) E ori e
  rw [show E.card = 7 by decide,card_univ,Fintype.card_fin] at b
  omega

/-- The same bound excludes the other five-vertex 2-tree. -/
theorem no_book [Fintype V] (hc : Thin c univ) : ¬ Graph.Copy c univ (Book.adj 3) := by
  open Book in
    let E : Finset (Node 3 × Node 3) :=
      {(l,r),(l,leaf 0),(l,leaf 1),(l,leaf 2),(r,leaf 0),(r,leaf 1),(r,leaf 2)}
    have ori : Graph.Oriented E := by unfold Graph.Oriented; decide
    have e : ∀ i j, (i,j) ∈ E → i ∈ univ ∧ j ∈ univ ∧ adj 3 i j := by
      letI : DecidableRel (adj 3) := by
        intro x y
        unfold adj arc
        infer_instance
      decide
    intro hit
    have b := edge_bound hc hit univ (subset_refl _) E ori e
    rw [show E.card = 7 by decide,card_univ,show Fintype.card (Node 3) = 5 by decide] at b
    omega

end Rainbow.Gem
