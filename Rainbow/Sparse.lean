import Rainbow.Fringe

/-! Same-label assembly, pseudoforests and arbitrary tree fringes. -/
open Finset
namespace Rainbow.Union
variable {W : Type*} [DecidableEq W] {R X Y : Finset W} {E D : Finset (W × W)}
    {G : W → W → Prop} {mid : Bool}

theorem Robust.merge (a : Robust mid X (draw D)) (b : Robust mid Y (draw E))
    (apart : Disjoint X Y) (left : ∀ e ∈ D, e.1 ∈ X ∧ e.2 ∈ X)
    (right : ∀ e ∈ E, e.1 ∈ Y ∧ e.2 ∈ Y) :
    Robust mid (X ∪ Y) (draw (D ∪ E)) := by
  let f (x : W) : W ⊕ W := if x ∈ X then .inl x else .inr x
  have l (x : W) (hx : x ∈ X) : f x = .inl x := if_pos hx
  have r (x : W) (hx : x ∈ Y) : f x = .inr x :=
    if_neg (fun h => disjoint_left.mp apart h hx)
  apply (a.add b).restrict
  refine ⟨f,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with u|u
    · rw [l x u];exact inl_mem_disjSum.mpr u
    · rw [r x u];exact inr_mem_disjSum.mpr u
  · intro x _ y _ eq
    have back (z) : Sum.elim id id (f z) = z := by unfold f;split <;> rfl
    exact (back _).symm.trans ((congrArg (Sum.elim id id) eq).trans (back _))
  intro x _ y _ edge
  have e : draw D x y ∨ draw E x y := by
    rcases edge with u|u
    · exact (mem_union.mp u).imp Or.inl Or.inl
    · exact (mem_union.mp u).imp Or.inr Or.inr
  rcases e with u|u
  · obtain ⟨hx,hy,_⟩ := (cover_draw left x y).mp u
    rw [l x hx,l y hy]
    exact u
  obtain ⟨hx,hy,_⟩ := (cover_draw right x y).mp u
  rw [r x hx,r y hy]
  exact u

theorem flower (p : Bouquets R ∅ X E) (h : X ≠ R) : Matched false X (draw E) :=
  ⟨flower_robust p,cycle_ceiling (cover_draw (p.info (by simp) (by simp)).2)
    (p.oriented (by simp) (by simp) (by simp [Graph.Oriented])) (p.cyclic h)⟩

theorem rings (p : Rings X E) : Robust false X (draw E) := by
  induction p with
  | empty => exact flower_robust .start
  | @add R D old m hm a cl inj fresh ih =>
    let Y := (range m).image a
    have zero : a 0 ∈ Y := mem_image_of_mem a (mem_range.mpr (by omega))
    have sub : ({a 0} : Finset W) ⊆ Y := singleton_subset_iff.mpr zero
    have u : Bouquets {a 0} ∅ Y (ringEdges m a) := by
      have step : Bouquets {a 0} ∅ ({a 0} ∪ Y) (∅ ∪ ringEdges m a) :=
        Bouquets.add .start hm a cl inj (by simp) (by
          intro i hi ne g
          exact ne (inj (mem_range.mpr hi) (mem_range.mpr (by omega)) (mem_singleton.mp g)))
      rw [union_eq_right.mpr sub,empty_union] at step
      exact step
    have dis : Disjoint R Y := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact fresh i (mem_range.mp hi) hx
    exact ih.merge (flower_robust u) dis old.info.2 (u.info (by simp) (by simp)).2

theorem pseudo (p : Pseudoforest X E) : Robust false X (draw E) := by
  obtain ⟨R,D,g,f⟩ := p
  exact (rings g).forest f g.info.2 (Graph.oriented ⟨R,D,g,.start⟩)

omit [DecidableEq W] in
theorem of_cover (cov : Graph.Covers G X E) : Fits X G X (draw E) :=
  ⟨id,fun _ h => h,fun _ _ _ _ e => e,fun x hx y hy g => (cov x y).mpr ⟨hx,hy,g⟩⟩

variable [DecidableRel G]

omit [DecidableEq W] in
theorem sparse (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (small : Graph.Sparse G X) : Robust false X G := by
  classical
  obtain ⟨E,p,cov,_⟩ := Graph.orient sym loop small
  exact (pseudo p).restrict (of_cover cov)

omit [DecidableEq W] in
theorem cyclic_sparse (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (small : Graph.Sparse G X) (cy : Graph.HasCycle G X) : Matched false X G := by
  classical
  obtain ⟨E,p,cov,f⟩ := Graph.orient sym loop small
  exact ⟨(pseudo p).restrict (of_cover cov),cycle_ceiling cov (Graph.oriented p) (f cy)⟩

end Rainbow.Union
