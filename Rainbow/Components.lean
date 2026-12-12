import Rainbow.Sparse
import Rainbow.Resilience

/-! An arbitrary finite partition of one graph. The index family can include
edgeless or disconnected pieces. A single upper witness is sufficient. -/
open Finset Filter
namespace Rainbow.Union
variable {W I : Type*} {X Y : Finset W} {G : W → W → Prop} {mid : Bool}

/-- Robustness is preserved in both directions across a disjoint cut. -/
theorem cut_iff [DecidableEq W] (apart : Disjoint X Y)
    (cut : ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, G x y → (x ∈ X ↔ y ∈ X)) :
    Robust mid (X ∪ Y) G ↔ Robust mid X G ∧ Robust mid Y G := by
  constructor
  · intro p
    exact ⟨p.restrict ⟨id,fun _ h => mem_union_left _ h,fun _ _ _ _ e => e,fun _ _ _ _ e => e⟩,
      p.restrict ⟨id,fun _ h => mem_union_right _ h,fun _ _ _ _ e => e,fun _ _ _ _ e => e⟩⟩
  rintro ⟨a,b⟩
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
  intro x hx y hy e
  have same := cut x hx y hy e
  by_cases p : x ∈ X
  · rw [l x p,l y (same.mp p)]
    exact e
  rw [r x ((mem_union.mp hx).resolve_left p),r y ((mem_union.mp hy).resolve_left (mt same.mpr p))]
  exact e

noncomputable def part [DecidableEq I] (X : Finset W) (f : W → I) (i : I) := X.filter fun x => f x = i

variable [DecidableEq I] {f : W → I} {J : Finset I}

lemma part_fits (X : Finset W) (G : W → W → Prop) (f : W → I) (i : I) :
    Fits (part X f i) G X G :=
  ⟨id,fun _ h => (mem_filter.mp h).1,fun _ _ _ _ e => e,fun _ _ _ _ e => e⟩

theorem component_iff (cover : ∀ x ∈ X, f x ∈ J)
    (cut : ∀ x ∈ X, ∀ y ∈ X, G x y → f x = f y) :
    Robust mid X G ↔ ∀ i ∈ J, Robust mid (part X f i) G := by
  classical
  refine ⟨fun p i _ => p.restrict (part_fits ..),?_⟩
  intro ok
  have base : Robust mid (∅ : Finset W) G := by
    have q : Robust false (∅ : Finset W) (draw ∅) := flower_robust .start
    have w : Robust false (∅ : Finset W) G :=
      q.restrict ⟨id,by simp,by simp,by simp⟩
    cases mid
    · exact w
    · exact w.middle
  have step : ∀ L ⊆ J, Robust mid (X.filter fun x => f x ∈ L) G := by
    intro L
    induction L using Finset.induction_on with
    | empty => intro _;simpa using base
    | @insert i L hi ih =>
      intro sub
      let T := X.filter fun x => f x ∈ L
      have eq : (X.filter fun x => f x ∈ insert i L) = part X f i ∪ T := by
        ext x
        simp [part,T,and_or_left]
      rw [eq]
      have dis : Disjoint (part X f i) T := by
        apply disjoint_left.mpr
        intro x hx hy
        exact hi ((mem_filter.mp hx).2 ▸ (mem_filter.mp hy).2)
      have st (x) (hx : x ∈ part X f i ∪ T) : x ∈ X :=
        (mem_union.mp hx).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
      refine (cut_iff dis ?_).mpr ⟨ok i (sub (mem_insert_self ..)),
        ih ((subset_insert ..).trans sub)⟩
      intro x hx y hy e
      simp only [part,mem_filter,st x hx,st y hy,cut _ (st x hx) _ (st y hy) e]
  simpa only [filter_true_of_mem cover] using step J Subset.rfl

/-- All pieces meet the same lower certificate, one piece supplies the upper
bound. No assumption on the orders of other graphs is involved. -/
theorem components (cover : ∀ x ∈ X, f x ∈ J)
    (cut : ∀ x ∈ X, ∀ y ∈ X, G x y → f x = f y)
    (all : ∀ i ∈ J, Robust mid (part X f i) G)
    (one : ∃ i ∈ J, Ceiling mid (part X f i) G) :
    Matched mid X G := by
  obtain ⟨i,_,u⟩ := one
  exact ⟨(component_iff cover cut).mpr all,u.up (part_fits ..)⟩

/-- Direct comparison with the minimum, including pieces for which no
threshold need exist. The least threshold for one fixed piece suffices. -/
theorem minimum (cover : ∀ x ∈ X, f x ∈ J)
    (cut : ∀ x ∈ X, ∀ y ∈ X, G x y → f x = f y)
    (all : ∀ i ∈ J, Robust mid (part X f i) G)
    {j : I} (hj : j ∈ J) (top : Ceiling mid (part X f j) G) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ N M : ℕ,
      IsLeast {n | Graph.Universal X G k n} N ∧
      IsLeast {n | Graph.Universal (part X f j) G k n} M ∧
      (∀ i ∈ J, ∀ m, Graph.Universal (part X f i) G k m → N ≤ m) ∧ M ≤ C*N := by
  obtain ⟨L,hL,ev⟩ := (components cover cut all ⟨j,hj,top⟩).order
  have matchJ : Matched mid (part X f j) G := ⟨all j hj,top⟩
  obtain ⟨_,_,ev'⟩ := matchJ.order
  refine ⟨(factor mid+1)*L,Nat.mul_pos (Nat.succ_pos _) hL,?_⟩
  filter_upwards [ev,ev'] with k a b
  obtain ⟨N,least,low,_⟩ := a
  obtain ⟨M,best,_,upper⟩ := b
  refine ⟨N,M,least,best,fun i _ m h => least.2 ((part_fits X G f i).upper h),?_⟩
  have v := (div_lt_iff₀ (by positivity : (0:ℝ) < L)).mp low
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [upper,mul_le_mul_of_nonneg_left v.le (by positivity : (0:ℝ) ≤ (factor mid:ℝ)+1)]

end Rainbow.Union
