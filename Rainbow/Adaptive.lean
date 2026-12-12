import Rainbow.Applications

/-! A quota common to the pieces and the entire target, with adaptive deletions. -/
open Filter Finset
namespace Rainbow.Union
variable {W I : Type*} {X R : Finset W} {G H : W → W → Prop} {mid : Bool}

/-- A version of forest extension independent of orientation once the
base and the extension have been presented by lists of edges. -/
theorem trees [DecidableEq W] {E D : Finset (W × W)} (p : Matched mid R G)
    (base : Graph.Covers G R D) (ori : Graph.Oriented D)
    (grow : ForestOver R D X E) (final : Graph.Covers H X E) :
    Matched mid X H := by
  have left : Fits R (draw D) R G :=
    ⟨id,fun _ h => h,fun _ _ _ _ e => e,fun x _ y _ g => ((base x y).mp g).2.2⟩
  have right : Fits X (draw E) X H :=
    ⟨id,fun _ h => h,fun _ _ _ _ e => e,fun x _ y _ g => ((final x y).mp g).2.2⟩
  have root : Matched mid R (draw D) := ⟨p.1.restrict left,p.2.up (of_cover base)⟩
  have t := root.forest grow (fun e g => ⟨((base e.1 e.2).mp (.inl g)).1,((base e.1 e.2).mp (.inl g)).2.1⟩) ori
  exact ⟨t.1.restrict (of_cover final),t.2.up right⟩

/-- The same realizable vector works for every realization, then every
permitted deletion, then the full union and each requested part. -/
theorem adaptive [DecidableEq I] {f : W → I} {J : Finset I}
    (cover : ∀ x ∈ X, f x ∈ J)
    (cut : ∀ x ∈ X, ∀ y ∈ X, G x y → f x = f y)
    (all : ∀ i ∈ J, Robust mid (part X f i) G) (h : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊rate mid k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (D : Finset (Fin n)) (F : Finset (Fin k)) (Q : Finset (Fin n × Fin n)),
      D.card^3 ≤ h^3*n → F.card ≤ h → (∀ x y, (x,y) ∈ Q → (y,x) ∈ Q) →
      k*Q.card ≤ 2*h*n.choose 2 →
        Survives c (univ \ D) F Q X G ∧
        ∀ i ∈ J, Survives c (univ \ D) F Q (part X f i) G := by
  obtain ⟨r,p⟩ := (component_iff cover cut).mpr all
  obtain ⟨L,hl,ev⟩ := resilient_joint mid r h
  refine ⟨L,hl,?_⟩
  filter_upwards [ev] with k t
  obtain ⟨w,ws,ex,a⟩ := t
  refine ⟨w,ws,ex,?_⟩
  intro c ok D F Q vd cf sym qe
  have choose := a c ok D F Q vd cf sym qe
  exact ⟨choose W X G p,fun i _ => choose W _ G (p.restrict (part_fits X G f i))⟩

end Rainbow.Union
