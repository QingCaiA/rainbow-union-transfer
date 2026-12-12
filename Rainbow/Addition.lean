import Rainbow.Certificate
import Mathlib.Data.Finset.Sum

/-! Sum of unrelated labelled targets. No edge colours are recycled. -/
open Finset
namespace Rainbow.Union
variable {W U J : Type*} {X : Finset W} {Y : Finset U} {Z : Finset J}
    {G : W → W → Prop} {H : U → U → Prop} {K : J → J → Prop}
    {mid : Bool} {r s : ℕ}

/-- Ordinary disjoint union of adjacency relations. -/
noncomputable def plus (G : W → W → Prop) (H : U → U → Prop) : W ⊕ U → W ⊕ U → Prop :=
  Sum.elim (fun x => Sum.elim (G x) (fun _ => False))
    (fun y => Sum.elim (fun _ => False) (H y))

def Fits (X : Finset W) (G : W → W → Prop) (Y : Finset U) (H : U → U → Prop) :=
  ∃ f : W → U, (∀ x ∈ X, f x ∈ Y) ∧ Set.InjOn f ↑X ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → H (f x) (f y)

theorem Fits.left (X : Finset W) (G : W → W → Prop) (Y : Finset U) (H : U → U → Prop) :
    Fits X G (X.disjSum Y) (plus G H) :=
  ⟨Sum.inl,fun _ h => inl_mem_disjSum.mpr h,fun _ _ _ _ e => Sum.inl.inj e,fun _ _ _ _ g => g⟩

theorem Fits.right (X : Finset W) (G : W → W → Prop) (Y : Finset U) (H : U → U → Prop) :
    Fits Y H (X.disjSum Y) (plus G H) :=
  ⟨Sum.inr,fun _ h => inr_mem_disjSum.mpr h,fun _ _ _ _ e => Sum.inr.inj e,fun _ _ _ _ g => g⟩

theorem Fits.trans (a : Fits X G Y H) (b : Fits Y H Z K) : Fits X G Z K := by
  obtain ⟨f,m,i,e⟩ := a
  obtain ⟨g,u,v,d⟩ := b
  exact ⟨g ∘ f,fun _ h => u _ (m _ h),
    fun _ h _ k z => i h k (v (m _ h) (m _ k) z),
    fun _ h _ k a => d _ (m _ h) _ (m _ k) (e _ h _ k a)⟩

theorem Fits.pull {V C : Type*} {c : V → V → C} (a : Fits X G Y H)
    (p : Graph.Copy c Y H) : Graph.Copy c X G := by
  obtain ⟨f,m,i,e⟩ := a
  obtain ⟨g,v,d⟩ := p
  refine ⟨g ∘ f,fun _ h _ k z => i h k (v (m _ h) (m _ k) z),?_⟩
  intro x h y k b u l w t a z
  rcases d _ (m _ h) _ (m _ k) (e _ h _ k b) _ (m _ l) _ (m _ t) (e _ l _ t a) z with j|j
  · exact .inl ⟨i h l j.1,i k t j.2⟩
  · exact .inr ⟨i h t j.1,i k l j.2⟩

theorem Fits.upper {k N : ℕ} (a : Fits X G Y H) (p : Graph.Universal X G k N) :
    Graph.Universal Y H k N := by
  intro n hn w hw
  obtain ⟨c,sc,m,no⟩ := p n hn w hw
  exact ⟨c,sc,m,fun t => no (a.pull t)⟩

theorem Cert.restrict (p : Cert mid Y H r) (a : Fits X G Y H) : Cert mid X G r := by
  intro V C _ _ _ c S B b A h w o out big
  obtain ⟨f,m,i,e⟩ := a
  obtain ⟨g,u,v,t,d⟩ := p h w o out big
  refine ⟨g ∘ f,fun _ l => u _ (m _ l),fun _ l _ k z => i l k (v (m _ l) (m _ k) z),
    fun _ l _ k b => t _ (m _ l) _ (m _ k) (e _ l _ k b),?_⟩
  intro x h y k b u l w t a z
  rcases d _ (m _ h) _ (m _ k) (e _ h _ k b) _ (m _ l) _ (m _ t) (e _ l _ t a) z with j|j
  · exact .inl ⟨i h l j.1,i k t j.2⟩
  · exact .inr ⟨i h t j.1,i k l j.2⟩

theorem Robust.restrict (p : Robust mid Y H) (a : Fits X G Y H) : Robust mid X G :=
  p.imp fun _ t => t.restrict a

/-- Charge even colours of nonedges in the first image. -/
theorem Cert.add (p : Cert mid X G r) (q : Cert mid Y H s) :
    Cert mid (X.disjSum Y) (plus G H) (max r (allowance s (X.card+X.card^2+1))) := by
  classical
  intro V C _ _ _ c S B b A h w o out big
  let d := X.card+X.card^2+1
  obtain ⟨f,l,i,a,e⟩ := (p.weaken (le_max_left _ _)) h w o out big
  let D := X.image f
  let F := insert o ((X ×ˢ X).image (tint c f))
  have fd : F.card ≤ d := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by rw [card_product,← sq];exact Nat.le_add_left _ _)) _)
  have dd : D.card ≤ d := card_image_le.trans (by unfold d;omega)
  obtain ⟨g,m,j,u,z⟩ := q.avoid h w o D F dd fd
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _))
      (cost_nonneg ..)) big)
  have sep (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : f x ≠ g y :=
    fun t => (mem_sdiff.mp (m y hy)).2 (mem_image.mpr ⟨x,hx,t⟩)
  have dis (x) (hx : x ∈ X) (y) (hy : y ∈ X) (v) (hv : v ∈ Y) (w) (hw : w ∈ Y)
      (k : H v w) : c (f x) (f y) ≠ c (g v) (g w) :=
    fun t => u _ hv _ hw k (mem_insert_of_mem
      (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,t⟩))
  refine ⟨Sum.elim f g,?_,?_,?_,?_⟩
  · rintro (x|y) h
    · exact l x (inl_mem_disjSum.mp h)
    · exact (mem_sdiff.mp (m y (inr_mem_disjSum.mp h))).1
  · rintro (x|x) hx (y|y) hy t <;>
      simp only [mem_coe,inl_mem_disjSum,inr_mem_disjSum] at hx hy
    · exact congrArg Sum.inl (i hx hy t)
    · exact (sep _ hx _ hy t).elim
    · exact (sep _ hy _ hx t.symm).elim
    · exact congrArg Sum.inr (j hx hy t)
  · rintro (x|x) hx (y|y) hy k <;>
      simp only [inl_mem_disjSum,inr_mem_disjSum,plus,Sum.elim] at hx hy k
    · exact a _ hx _ hy k
    · exact fun t => u _ hx _ hy k (mem_insert.mpr (.inl (mem_singleton.mp t)))
  rintro (x|x) hx (y|y) hy k (v|v) hv (w|w) hw t eq <;>
    simp only [inl_mem_disjSum,inr_mem_disjSum,plus,Sum.elim] at hx hy k hv hw t <;> try contradiction
  · simpa only [Sum.inl.injEq] using e _ hx _ hy k _ hv _ hw t eq
  · exact (dis _ hx _ hy _ hv _ hw t eq).elim
  · exact (dis _ hv _ hw _ hx _ hy k eq.symm).elim
  · simpa only [Sum.inr.injEq] using z _ hx _ hy k _ hv _ hw t eq

theorem Robust.add (p : Robust mid X G) (q : Robust mid Y H) :
    Robust mid (X.disjSum Y) (plus G H) := by
  obtain ⟨_,h⟩ := p
  obtain ⟨_,j⟩ := q
  exact ⟨_,h.add j⟩

end Rainbow.Union
