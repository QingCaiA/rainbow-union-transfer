import Rainbow.Components
import Rainbow.Books
import Rainbow.Wind

/-! Explicit orders for heterogeneous disjoint sums. -/
open Finset Filter
namespace Rainbow.Union

/-- Arbitrary non-induced subgraphs can be used as further pieces. -/
theorem sandwich {W U J : Type*} {X : Finset W} {Y : Finset U} {Z : Finset J}
    {G : W → W → Prop} {H : U → U → Prop} {K : J → J → Prop} {mid : Bool}
    (low : Robust mid Z K) (high : Ceiling mid Y H)
    (left : Fits Y H X G) (right : Fits X G Z K) :
    Matched mid X G := ⟨low.restrict right,high.up left⟩

/-- One or more copies of the same graph with unrelated vertex labels. -/
def copies {W : Type*} (m : ℕ) (G : W → W → Prop) (x y : Fin m × W) :=
  x.1 = y.1 ∧ G x.2 y.2

theorem repeat_graph {W : Type*} {X : Finset W} {G : W → W → Prop} {mid : Bool}
    (p : Matched mid X G) (m : ℕ) (hm : 1 ≤ m) :
    Matched mid (univ ×ˢ X) (copies m G) := by
  classical
  let Y : Finset (Fin m × W) := univ ×ˢ X
  have lo (i : Fin m) : Fits (part Y Prod.fst i) (copies m G) X G := by
    refine ⟨Prod.snd,fun _ h => (mem_product.mp (mem_filter.mp h).1).2,?_,fun _ _ _ _ e => e.2⟩
    intro x hx y hy eq
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
  let j : Fin m := ⟨0,hm⟩
  have up : Fits X G (part Y Prod.fst j) (copies m G) :=
    ⟨fun x => (j,x),fun x hx => mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hx⟩,rfl⟩,
     fun _ _ _ _ e => (Prod.mk.inj e).2,fun _ _ _ _ e => ⟨rfl,e⟩⟩
  exact components (J := univ) (f := Prod.fst) (fun _ _ => mem_univ _) (fun _ _ _ _ e => e.1)
    (fun i _ => p.1.restrict (lo i)) ⟨j,mem_univ _,p.2.up up⟩

theorem many_diamonds (m : ℕ) (hm : 1 ≤ m) : ∃ L : ℕ, 0 < L ∧
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal (univ ×ˢ univ) (copies m (Book.adj 2)) k n} N ∧
      scale k / L < N ∧ (N:ℝ) ≤ 801*scale k :=
  high_order (repeat_graph diamond m hm)

theorem many_gems (m : ℕ) (hm : 1 ≤ m) : ∃ L : ℕ, 0 < L ∧
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal (univ ×ˢ univ) (copies m (Gem.square 5)) k n} N ∧
      cubeScale k / L < N ∧ (N:ℝ) ≤ 49153*cubeScale k :=
  middle_order (repeat_graph gem m hm)

variable {W : Type*} {X : Finset W} {G : W → W → Prop} [DecidableRel G]

theorem mixed_high (t m : ℕ) (hm : 1 ≤ m) (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (sm : Graph.Sparse G X) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal (((univ ×ˢ univ).disjSum univ).disjSum X)
        (plus (plus (copies m (Book.adj 2)) (Graph.Wind t)) G) k n} N ∧
      scale k / L < N ∧ (N:ℝ) ≤ 801*scale k :=
  high_order (((repeat_graph diamond m hm).left (wind_robust t)).left (sparse sym loop sm))

theorem mixed_middle (t u m : ℕ) (hm : 1 ≤ m) (sym : ∀ x y, G x y → G y x)
    (loop : ∀ x, ¬ G x x) (sm : Graph.Sparse G X) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal ((((univ ×ˢ univ).disjSum univ).disjSum univ).disjSum X)
        (plus (plus (plus (copies m (Gem.square 5)) (Book.adj u)) (Graph.Wind t)) G) k n} N ∧
      cubeScale k / L < N ∧ (N:ℝ) ≤ 49153*cubeScale k :=
  middle_order ((((repeat_graph gem m hm).left ⟨_,book_cert u⟩).left
    (wind_robust t).middle).left (sparse sym loop sm).middle)

end Rainbow.Union
