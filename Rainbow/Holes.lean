import Rainbow.Safe
import Rainbow.Packing
import Rainbow.Tips

/-! The colour o marks missing edges. Only intact spines are constrained. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V} {o : C}

open scoped Classical
theorem pack_safe (sc : ∀ x y, c x y = c y x) (xy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    (ok : c x y ≠ o) {f : Fin t → V} (p : ∀ i, Page c x y (f i))
    (go : ∀ i, f i ∈ S ∧ c x (f i) ≠ o ∧ c y (f i) ≠ o)
    (d : ∀ i j, i ≠ j → Disjoint (inks c x y (f i)) (inks c x y (f j))) :
    Safe c S {o} univ (adj t) := by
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
  have good (a b : Node t) (u : arc a b) : c (g a) (g b) ≠ o := by
    rcases u with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · exact ok
    · exact (go i).2.1
    · exact (go i).2.2
  refine ⟨g,?_,?_,?_,?_⟩
  · rintro (_|(_|i)) _
    · exact hx
    · exact hy
    · exact (go i).1
  · rintro (_|(_|i)) _ (_|(_|j)) _ <;>
      simp [g,xy,Ne.symm xy,lx,ry,fun i => Ne.symm (lx i),fun i => Ne.symm (ry i),inj.eq_iff]
  · rintro a _ b' _ (u|u) h
    · exact good _ _ u (mem_singleton.mp h)
    · exact good _ _ u ((sc _ _).trans (mem_singleton.mp h))
  rintro a _ b' _ (u|u) i _ j _ (v'|v') e
  · exact Or.inl (same _ _ _ _ u v' e)
  · exact Or.inr (same _ _ _ _ u v' (e.trans (sc _ _)))
  · exact Or.inr (same _ _ _ _ u v' ((sc _ _).trans e)).symm
  · exact Or.inl (same _ _ _ _ u v' ((sc _ _).trans (e.trans (sc _ _)))).symm


def Valid (c : V → V → C) (S : Finset V) (o : C) (x y z : V) : Prop :=
  Page c x y z ∧ z ∈ S ∧ c x z ≠ o ∧ c y z ≠ o

structure Cover (c : V → V → C) (S : Finset V) (o : C) (q : ℕ) where
  L : V → V → Finset C
  size : ∀ x ∈ S, ∀ y ∈ S, (L x y).card ≤ q
  hit : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → y ≠ z → c x y ≠ o →
    c x z = c y z ∨ c x z ∈ L x y ∨ c y z ∈ L x y

def Intersect (c : V → V → C) (S : Finset V) (o : C) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ v ∈ S, ∀ w ∈ S, x ≠ v → y ≠ v → x ≠ w → y ≠ w →
    c x v ≠ c y v → c x v ≠ c x y → c y v ≠ c x y →
    c x w ≠ c y w → c x w ≠ c x y → c y w ≠ c x y →
    c x y ≠ o → c x v ≠ o → c y v ≠ o → c x w ≠ o → c y w ≠ o →
    c x v = c x w ∨ c x v = c y w ∨ c y v = c x w ∨ c y v = c y w

def Limited (c : V → V → C) (S : Finset V) (o : C) (b : ℕ) : Prop :=
  ∀ x ∈ S, (nbr c S {o} x).card ≤ b

lemma no_two (sc : ∀ x y, c x y = c y x) (bad : ¬ Safe c S {o} univ (adj 2)) :
    Intersect c S o := by
  intro x hx y hy v hv w hw xv yv xw yw dv lv rv dw lw rw' u a g d e
  have xy : x ≠ y := by rintro rfl; exact dv rfl
  by_contra! ne
  have di : Disjoint (inks c x y v) (inks c x y w) := by
    apply disjoint_left.mpr
    intro k hk he
    simp only [inks,mem_insert,mem_singleton] at hk he
    rcases hk with rfl|rfl <;> rcases he with h|h
    · exact ne.1 h
    · exact ne.2.1 h
    · exact ne.2.2.1 h
    · exact ne.2.2.2 h
  apply bad
  let f : Fin 2 → V := fun i => if i = 0 then v else w
  apply pack_safe sc xy hx hy u (f := f)
  · intro i
    unfold f
    split
    · exact ⟨xv,yv,dv,lv,rv⟩
    · exact ⟨xw,yw,dw,lw,rw'⟩
  · intro i
    unfold f
    split
    · exact ⟨hv,a,g⟩
    · exact ⟨hw,d,e⟩
  intro i j ij
  unfold f
  split <;> split
  · omega
  · exact di
  · exact di.symm
  · omega

theorem diamond_lists (sc : ∀ x y, c x y = c y x) (bad : ¬ Safe c S {o} univ (adj 2)) :
    Nonempty (Cover c S o 4) := by
  have ex (x y : V) : ∃ L : Finset C, L.card ≤ 4 ∧
      ∀ z ∈ S, x ∈ S → y ∈ S → x ≠ z → y ≠ z → c x y ≠ o →
      c x z = c y z ∨ c x z ∈ L ∨ c y z ∈ L := by
    by_cases g : ∃ v, Valid c S o x y v
    · obtain ⟨v,p,hv,a,b'⟩ := g
      refine ⟨[o,c x y,c x v,c y v].toFinset,(List.toFinset_card_le _).trans (by simp),?_⟩
      intro z hz hx hy xz yz u
      by_contra! no
      simp at no
      have j := no_two sc bad x hx y hy v hv z hz p.xv p.yv xz yz p.diff p.left p.right
        no.1 no.2.1.2.1 no.2.2.2.1 u a b' no.2.1.1 no.2.2.1
      rcases j with j|j|j|j
      · exact no.2.1.2.2.1 j.symm
      · exact no.2.2.2.2.1 j.symm
      · exact no.2.1.2.2.2 j.symm
      · exact no.2.2.2.2.2 j.symm
    refine ⟨{o,c x y},(card_insert_le _ _).trans (by simp),?_⟩
    intro z hz _ _ xz yz _
    by_contra! no
    simp at no
    exact g ⟨z,⟨xz,yz,no.1,no.2.1.2,no.2.2.2⟩,hz,no.2.1.1,no.2.2.1⟩
  choose L h using ex
  exact ⟨L,fun x _ y _ => (h x y).1,fun x hx y hy z hz => (h x y).2 z hz hx hy⟩

end Rainbow.Book
