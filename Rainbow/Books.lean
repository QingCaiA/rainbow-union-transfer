import Rainbow.Damage
import Rainbow.Thresholds
import Rainbow.Results

/-! Independently reusable certificates for pages and the five-vertex path square. -/
open Finset Filter
namespace Rainbow.Union
open Book

theorem diamond_cert : Cert false univ (adj 2) 800000000000000000 := by
  intro V C _ _ _ c S B b A H w o out big
  by_contra bad
  have d := diamond_damage H out w.room bad
  unfold cost at big
  push_cast at big
  linarith only [big,d,sq_nonneg (b:ℝ)]

theorem diamond : Matched false univ (adj 2) := by
  refine ⟨⟨_,diamond_cert⟩,?_⟩
  filter_upwards [upper,eventually_ge_atTop 1] with k up hk n hn w hw
  have size : 800*scale k ≤ n := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (by simpa [factor,rate] using hn))
  obtain ⟨c,sc,m,h⟩ := realize hk (up n size w hw)
  refine ⟨c,sc,m,?_⟩
  intro p
  obtain ⟨x,y,v,xy,a⟩ := to_page p (by decide)
  exact h 3 le_rfl (page_ring sc xy a)

private lemma medium {W : Type*} {G : W → W → Prop} {X : Finset W} (q : ℕ)
    (lists : ∀ {V C : Type} [DecidableEq V] [DecidableEq C] {c : V → V → C}
      {S : Finset V} {o : C}, (∀ x y, c x y = c y x) →
      ¬ Safe c S {o} X G → Gem.Supply c S o q) :
    Cert true X G (Gem.coeff q+4) := by
  intro V C _ _ _ c S B b A H w o out big
  by_contra bad
  obtain ⟨cap,size,room⟩ := w.extra rfl
  have d := medium_damage H out cap size room (q := q)
    (fun T sub => lists H.sym fun p => bad (p.mono sub))
  have le := mul_le_mul_of_nonneg_left (cost_base S.card b A) (Nat.cast_nonneg (Gem.coeff q+4))
  exact not_le.mpr (lt_of_le_of_lt le big) (by exact_mod_cast d)

theorem book_cert (t : ℕ) : Cert true univ (adj t) (Gem.coeff (2*(t-1)+2)+4) :=
  medium _ fun sc bad => Gem.book_lists sc bad

theorem gem_cert : Cert true univ (Gem.square 5) (Gem.coeff 10+4) :=
  medium _ fun sc bad => Gem.gem_lists sc bad

theorem books (t : ℕ) (ht : 3 ≤ t) : Matched true univ (adj t) := by
  refine ⟨⟨_,book_cert t⟩,?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk n hn w hw
  have size : 49152*cubeScale k ≤ n := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (by simpa [factor,rate] using hn))
  have pos : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  obtain ⟨c,⟨sc,m⟩,_,free⟩ := all_books (n := n) hk (by linarith) hw
  exact ⟨c,sc,m,free t ht⟩

theorem gem : Matched true univ (Gem.square 5) := by
  refine ⟨⟨_,gem_cert⟩,?_⟩
  filter_upwards [eventually_ge_atTop 4096] with k hk n hn w hw
  have size : 49152*cubeScale k ≤ n := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (by simpa [factor,rate] using hn))
  obtain ⟨c,sc,m,h⟩ := Gem.universal_thin hk size w hw
  exact ⟨c,sc,m,Gem.no_gem h⟩

end Rainbow.Union
