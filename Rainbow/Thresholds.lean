import Rainbow.Addition
import Rainbow.Forcing

/-! Least thresholds. The finite upper certificate passes to any supergraph. -/
open Filter Finset
namespace Rainbow.Union

noncomputable def factor (mid : Bool) : ℕ := if mid then 49152 else 800

def Ceiling {W : Type*} (mid : Bool) (X : Finset W) (G : W → W → Prop) :=
  ∀ᶠ k : ℕ in atTop, Graph.Universal X G k ⌈(factor mid:ℝ)*rate mid k⌉₊

def Matched {W : Type*} (mid : Bool) (X : Finset W) (G : W → W → Prop) :=
  Robust mid X G ∧ Ceiling mid X G

variable {W U : Type*} {X : Finset W} {Y : Finset U} {G : W → W → Prop} {H : U → U → Prop}
  {mid : Bool}

theorem Ceiling.up (p : Ceiling mid X G) (a : Fits X G Y H) : Ceiling mid Y H :=
  p.mono fun _ h => a.upper h

theorem Matched.left (p : Matched mid X G) (q : Robust mid Y H) :
    Matched mid (X.disjSum Y) (plus G H) :=
  ⟨p.1.add q,p.2.up (Fits.left ..)⟩

theorem Matched.right (p : Robust mid X G) (q : Matched mid Y H) :
    Matched mid (X.disjSum Y) (plus G H) :=
  ⟨p.add q.1,q.2.up (Fits.right ..)⟩

/-- The marker is true when some branch carries the four-thirds ceiling. -/
theorem Matched.add {i j : Bool} (p : Matched i X G) (q : Matched j Y H) :
    Matched (i || j) (X.disjSum Y) (plus G H) := by
  cases i <;> cases j
  · exact p.left q.1
  · exact Matched.right p.1.middle q
  · exact p.left q.1.middle
  · exact p.left q.1

theorem rate_large (mid : Bool) : ∀ᶠ k : ℕ in atTop, 1 ≤ rate mid k := by
  cases mid
  · exact scale_large.eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact Real.one_le_rpow (by exact_mod_cast hk) (by norm_num : (0:ℝ) ≤ 4/3)

theorem Matched.order (p : Matched mid X G) : ∃ L : ℕ, 0 < L ∧
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Graph.Universal X G k n} N ∧
      rate mid k / L < N ∧ (N:ℝ) ≤ ((factor mid:ℝ)+1)*rate mid k := by
  classical
  obtain ⟨⟨r,cert⟩,up⟩ := p
  obtain ⟨L,hL,hit⟩ := joint mid r 0
  refine ⟨L,hL,?_⟩
  filter_upwards [up,hit,rate_large mid] with k hu hl hs
  have ex : ∃ N : ℕ, Graph.Universal X G k N := ⟨_,hu⟩
  have nonneg : 0 ≤ rate mid k := by linarith
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,force⟩ := hl
    obtain ⟨c,sym,m,free⟩ := Nat.find_spec ex _ low w ws
    exact free (force c ⟨sym,m⟩ ∅ ∅ (by simp) (by simp) W X G cert).copy
  · have hn : (Nat.find ex : ℝ) ≤ ↑⌈(factor mid:ℝ)*rate mid k⌉₊ :=
      Nat.cast_le.mpr (Nat.find_min' ex hu)
    have a := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (factor mid:ℝ)*rate mid k)
    linarith only [hn,a,hs]

theorem high_order (p : Matched false X G) : ∃ L : ℕ, 0 < L ∧
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Graph.Universal X G k n} N ∧
      scale k / L < N ∧ (N:ℝ) ≤ 801*scale k := by
  simpa [rate,factor,show (800:ℝ)+1 = 801 by norm_num] using p.order

theorem middle_order (p : Matched true X G) : ∃ L : ℕ, 0 < L ∧
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Graph.Universal X G k n} N ∧
      cubeScale k / L < N ∧ (N:ℝ) ≤ 49153*cubeScale k := by
  simpa [rate,factor,show (49152:ℝ)+1 = 49153 by norm_num] using p.order

theorem cycle_ceiling {E : Finset (W × W)} (cov : Graph.Covers G X E)
    (ori : Graph.Oriented E) (cy : Cyclic X E) : Ceiling false X G := by
  filter_upwards [cyclic_upper cy] with k h
  apply (Graph.universal_iff cov ori _ _).mpr
  simpa [factor,rate] using h

end Rainbow.Union
