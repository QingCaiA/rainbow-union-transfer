import Rainbow.Packing
import Mathlib.Data.Fintype.Sum
/-! A block colouring with a two-colour transversal on every spine. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

def Touch (d i j a b : C) :=
  a = b ∨ a = d ∨ b = d ∨ a = i ∨ b = i ∨ a = j ∨ b = j

lemma Touch.flip {d i j a b : C} (h : Touch d i j a b) : Touch d i j b a := by
  rcases h with h|h|h|h|h|h|h
  · exact .inl h.symm
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))

def Shield (c : V → V → C) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ i j, ∀ z ∈ S, Touch (c x y) i j (c x z) (c y z)

theorem no_three [Fintype V] (shield : Shield c univ) (ht : 3 ≤ t) :
    ¬ Graph.Copy c univ (adj t) := by
  rintro ⟨g,_,h⟩
  obtain ⟨i,j,hit⟩ := shield (g l) (mem_univ _) (g r) (mem_univ _)
  have base' : adj t l r := .inl (.inl ⟨rfl,rfl⟩)
  have le' (a : Fin t) : adj t l (leaf a) := .inl (.inr (.inl ⟨a,rfl,rfl⟩))
  have ri' (a : Fin t) : adj t r (leaf a) := .inl (.inr (.inr ⟨a,rfl,rfl⟩))
  have edge {x y u v} (p : adj t x y) (z : adj t u v) :=
    h x (mem_univ _) y (mem_univ _) p u (mem_univ _) v (mem_univ _) z
  let uses (a : Fin t) (d : C) :=
    c (g l) (g (leaf a)) = d ∨ c (g r) (g (leaf a)) = d
  have cover (a : Fin t) : uses a i ∨ uses a j := by
    rcases hit (g (leaf a)) (mem_univ _) with e|e|e|e|e|e|e
    · have := edge (le' a) (ri' a) e; simp [l,r,leaf] at this
    · have := edge (le' a) base' e; simp [l,r,leaf] at this
    · have := edge (ri' a) base' e; simp [l,r,leaf] at this
    · exact .inl (.inl e)
    · exact .inl (.inr e)
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  have unique (a b : Fin t) (d : C) (p : uses a d) (z : uses b d) : a = b := by
    rcases p with p|p <;> rcases z with z|z
    · simpa [l,leaf] using edge (le' a) (le' b) (p.trans z.symm)
    · have := edge (le' a) (ri' b) (p.trans z.symm); simp [l,r,leaf] at this
    · have := edge (ri' a) (le' b) (p.trans z.symm); simp [l,r,leaf] at this
    · simpa [r,leaf] using edge (ri' a) (ri' b) (p.trans z.symm)
  have small (d : C) : count univ (fun a => uses a d) ≤ 1 :=
    card_le_one.mpr fun a ha b hb => unique a b d (mem_sel.mp ha).2 (mem_sel.mp hb).2
  have few := (split_count _ _ (U := univ) (fun a _ => cover a)).trans
    (Nat.add_le_add (small i) (small j))
  rw [card_univ,Fintype.card_fin] at few
  omega

section
variable {X Y I : Type*} [LinearOrder X] [LinearOrder I]
    {p : X → C} {q' : I → C} {u : X → I} {v' : Y → I} {d : Y → C} {f : X → Y → C}

def Format (u : X → I) (v' : Y → I) (p : X → C) (d : Y → C) (f : X → Y → C) :=
  ∀ x y, f x y = p x ∨ (u x = v' y ∧ f x y = d y)

noncomputable def paint (p : X → C) (v' : Y → I) (q' : I → C) (f : X → Y → C)
    (x y : X ⊕ Y) : C :=
  Sum.elim (fun a => Sum.elim (fun b => p (min a b)) (f a) y)
    (fun a => Sum.elim (fun b => f b a) (fun b => q' (min (v' a) (v' b))) y) x

theorem paint_sym (p : X → C) (v' : Y → I) (q' : I → C) (f : X → Y → C)
    (x y : X ⊕ Y) : paint p v' q' f x y = paint p v' q' f y x := by
  cases x <;> cases y <;> simp [paint,min_comm]

private lemma no_page {Z : Type*} [LinearOrder Z] (a b z : Z) (p : Z → C) (i j : C) :
    Touch (p (min a b)) i j (p (min a z)) (p (min b z)) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    rcases le_total a z with k|k
    · exact .inr (.inl (by rw [min_eq_left k]))
    exact .inl (by rw [min_eq_right k,min_eq_right (k.trans h)])
  · rw [min_eq_right h]
    rcases le_total b z with k|k
    · exact .inr (.inr (.inl (by rw [min_eq_left k])))
    exact .inl (by rw [min_eq_right (k.trans h),min_eq_right k])

open scoped Classical
private lemma mixed (h : Format u v' p d f) (x : X) (y : Y) (q' : I → C) :
    ∃ i j, ∀ z, Touch (f x y) i j (paint p v' q' f (.inl x) z)
      (paint p v' q' f (.inr y) z) := by
  refine ⟨if f x y = p x then d y else p x, q' (min (v' y) (u x)),?_⟩
  rintro (z|z)
  · change Touch _ _ _ (p (min x z)) (f z y)
    rcases le_total x z with a|a
    · rw [min_eq_left a]
      by_cases g : f x y = p x
      · exact .inr (.inl g.symm)
      · exact .inr (.inr (.inr (.inl (by rw [if_neg g]))))
    rw [min_eq_right a]
    rcases h z y with e|⟨_,e⟩
    · exact .inl e.symm
    by_cases g : f x y = p x
    · exact .inr (.inr (.inr (.inr (.inl (by rw [if_pos g,e])))))
    exact .inr (.inr (.inl (e.trans ((h x y).resolve_left g).2.symm)))
  · change Touch _ _ _ (f x z) (q' (min (v' y) (v' z)))
    rcases h x z with e|⟨g,_⟩
    · by_cases a : f x y = p x
      · exact .inr (.inl (e.trans a.symm))
      exact .inr (.inr (.inr (.inl (by rw [if_neg a,e]))))
    exact .inr (.inr (.inr (.inr (.inr (.inr (by rw [g]))))))

/-- One realization excludes every book of three or more pages. -/
theorem protected_paint [Fintype X] [Fintype Y] (h : Format u v' p d f) (q' : I → C) :
    Shield (paint p v' q' f) univ := by
  rintro (x|x) _ (y|y) _
  · refine ⟨p x,p y,?_⟩
    rintro (z|z) _
    · exact no_page x y z p _ _
    · change Touch _ _ _ (f x z) (f y z)
      rcases h x z with e|⟨_,e⟩
      · exact .inr (.inr (.inr (.inl e)))
      rcases h y z with g|⟨_,g⟩
      · exact .inr (.inr (.inr (.inr (.inr (.inr g)))))
      · exact .inl (e.trans g.symm)
  · obtain ⟨i,j,g⟩ := mixed h x y q'
    exact ⟨i,j,fun z _ => g z⟩
  · obtain ⟨i,j,g⟩ := mixed h y x q'
    exact ⟨i,j,fun z _ => (g z).flip⟩
  · refine ⟨d x,d y,?_⟩
    rintro (z|z) _
    · change Touch _ _ _ (f z x) (f z y)
      rcases h z x with e|⟨_,e⟩
      · rcases h z y with g|⟨_,g⟩
        · exact .inl (e.trans g.symm)
        exact .inr (.inr (.inr (.inr (.inr (.inr g)))))
      exact .inr (.inr (.inr (.inl e)))
    · exact no_page (v' x) (v' y) (v' z) q' _ _
end
end Rainbow.Book
