import Rainbow.Spines
import Rainbow.Graph
import Mathlib.Data.Fintype.Option
/-! The book as an undirected graph and its rainbow pages. -/
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical

abbrev Node (t : ℕ) := Option (Option (Fin t))
noncomputable abbrev l : Node t := none
noncomputable abbrev r : Node t := some none
noncomputable abbrev leaf (i : Fin t) : Node t := some (some i)

def arc (x y : Node t) :=
  (x = l ∧ y = r) ∨ (∃ i, x = l ∧ y = leaf i) ∨ (∃ i, x = r ∧ y = leaf i)

/-- K₂ joined to an independent set of size t. The spine is l--r. -/
def adj (t : ℕ) (x y : Node t) := arc x y ∨ arc y x

theorem simple (t : ℕ) : (∀ x y, adj t x y → adj t y x) ∧ ∀ x, ¬ adj t x x := by
  refine ⟨fun _ _ h => Or.symm h,?_⟩
  rintro (_|(_|i)) <;> simp [adj,arc,l,r,leaf]

theorem diamond_graph :
    ∀ x y : Node 2, adj 2 x y ↔
      x ≠ y ∧ ¬ (x = leaf 0 ∧ y = leaf 1) ∧ ¬ (x = leaf 1 ∧ y = leaf 0) := by
  rintro (_|(_|i)) (_|(_|j)) <;> simp [adj,arc,l,r,leaf]
  all_goals omega

structure Page (c : V → V → C) (x y v : V) : Prop where
  xv : x ≠ v
  yv : y ≠ v
  diff : c x v ≠ c y v
  left : c x v ≠ c x y
  right : c y v ≠ c x y

noncomputable def inks (c : V → V → C) (x y v : V) : Finset C := {c x v,c y v}

def Pack (c : V → V → C) (x y : V) (t : ℕ) :=
  ∃ f : Fin t → V, (∀ i, Page c x y (f i)) ∧
    ∀ i j, i ≠ j → Disjoint (inks c x y (f i)) (inks c x y (f j))

variable [Fintype V]

theorem from_pack (sc : ∀ x y, c x y = c y x) (xy : x ≠ y) (h : Pack c x y t) :
    Graph.Copy c univ (adj t) := by
  obtain ⟨f,p,d⟩ := h
  let g (a : Node t) := Option.rec (motive := fun _ => V) x (fun b' => Option.rec (motive := fun _ => V) y f b') a
  have dis (i j : Fin t) {z : C} (u : z ∈ inks c x y (f i)) (v' : z ∈ inks c x y (f j)) :
      i = j := by
    by_contra e
    exact disjoint_left.mp (d i j e) u v'
  have inj : Function.Injective f := by
    intro i j e
    exact dis i j (z := c x (f i)) (by simp [inks]) (by simp [inks,e])
  have read₀ : g l = x := rfl
  have read₁ : g r = y := rfl
  have read₂ (i : Fin t) : g (leaf i) = f i := rfl
  have lx (i) := (p i).xv
  have ry (i) := (p i).yv
  have same (a b' u w : Node t) (h₁ : arc a b') (h₂ : arc u w)
      (e : c (g a) (g b') = c (g u) (g w)) : a = u ∧ b' = w := by
    rcases h₁ with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩ <;>
      rcases h₂ with ⟨rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩ <;>
      simp only [read₀,read₁,read₂] at e
    · exact ⟨rfl,rfl⟩
    · exact ((p j).left e.symm).elim
    · exact ((p j).right e.symm).elim
    · exact ((p i).left e).elim
    · have eq := dis i j (z := c x (f i)) (by simp [inks]) (by simp [inks,e])
      rw [eq]; exact ⟨rfl,rfl⟩
    · have eq := dis i j (z := c x (f i)) (by simp [inks]) (by simp [inks,e])
      subst j; exact ((p i).diff e).elim
    · exact ((p i).right e).elim
    · have eq := dis i j (z := c y (f i)) (by simp [inks]) (by simp [inks,e])
      subst j; exact ((p i).diff e.symm).elim
    · have eq := dis i j (z := c y (f i)) (by simp [inks]) (by simp [inks,e])
      rw [eq]; exact ⟨rfl,rfl⟩
  refine ⟨g,?_,?_⟩
  · rintro (_|(_|i)) _ (_|(_|j)) _ <;>
      simp [g,xy,Ne.symm xy,lx,ry,fun i => Ne.symm (lx i),fun i => Ne.symm (ry i),inj.eq_iff]
  rintro a _ b' _ (u|u) i _ j _ (v'|v') e
  · exact Or.inl (same _ _ _ _ u v' e)
  · exact Or.inr (same _ _ _ _ u v' (e.trans (sc _ _)))
  · exact Or.inr (same _ _ _ _ u v' ((sc _ _).trans e)).symm
  · exact Or.inl (same _ _ _ _ u v' ((sc _ _).trans (e.trans (sc _ _)))).symm

theorem to_page (h : Graph.Copy c univ (adj t)) (ht : 1 ≤ t) :
    ∃ x y v, x ≠ y ∧ Page c x y v := by
  obtain ⟨f,g,e⟩ := h
  let z := leaf (⟨0,ht⟩ : Fin t)
  have a : adj t l r := Or.inl (Or.inl ⟨rfl,rfl⟩)
  have b' : adj t l z := Or.inl (Or.inr (Or.inl ⟨_,rfl,rfl⟩))
  have d : adj t r z := Or.inl (Or.inr (Or.inr ⟨_,rfl,rfl⟩))
  have one : Function.Injective f := fun _ _ eq => g (mem_univ _) (mem_univ _) eq
  have edge {x y u w} (u' : adj t x y) (v' : adj t u w) :=
    e x (mem_univ _) y (mem_univ _) u' u (mem_univ _) w (mem_univ _) v'
  refine ⟨f l,f r,f z,?_,?_,?_,?_,?_,?_⟩
  · simp [one.eq_iff,l,r]
  · simp [one.eq_iff,l,z,leaf]
  · simp [one.eq_iff,r,z,leaf]
  · intro eq; have := edge b' d eq; simp [l,r,z,leaf] at this
  · intro eq; have := edge b' a eq; simp [l,r,z,leaf] at this
  · intro eq; have := edge d a eq; simp [l,r,z,leaf] at this

theorem page_ring (sc : ∀ x y, c x y = c y x) (xy : x ≠ y) (p : Page c x y v) :
    RingIn c univ ∅ 3 := by
  let f (i : ℕ) := if i = 1 then y else if i = 2 then v else x
  have enum (i : ℕ) (hi : i ∈ (↑(range 3) : Set ℕ)) : i = 0 ∨ i = 1 ∨ i = 2 := by
    have := mem_range.mp hi; omega
  refine ⟨f,rfl,?_,?_,fun _ _ => ⟨mem_univ _,not_mem_empty _⟩⟩
  · intro i hi j hj
    rcases enum i hi with rfl|rfl|rfl <;> rcases enum j hj with rfl|rfl|rfl <;>
      simp [f,xy,Ne.symm xy,p.xv,p.yv,Ne.symm p.xv,Ne.symm p.yv]
  · intro i hi j hj
    rcases enum i hi with rfl|rfl|rfl <;> rcases enum j hj with rfl|rfl|rfl <;>
      simp [f,sc v x,p.diff,p.left,p.right,Ne.symm p.diff,Ne.symm p.left,Ne.symm p.right]

end Rainbow.Book
