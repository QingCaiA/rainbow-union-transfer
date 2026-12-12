import Rainbow.Graph

/-! The same map must separate *all* unordered edges and avoid the forbidden palette. -/
open Finset
namespace Rainbow
variable {V W C : Type*}

def Safe (c : V → V → C) (S : Finset V) (F : Finset C) (X : Finset W)
    (G : W → W → Prop) : Prop :=
  ∃ f : W → V, (∀ x ∈ X, f x ∈ S) ∧ Set.InjOn f ↑X ∧
    (∀ x ∈ X, ∀ y ∈ X, G x y → c (f x) (f y) ∉ F) ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)

variable {c : V → V → C} {S T : Finset V} {F : Finset C} {X : Finset W} {G : W → W → Prop}

theorem Safe.copy (p : Safe c S F X G) : Graph.Copy c X G := by
  obtain ⟨f,_,i,_,e⟩ := p
  exact ⟨f,i,e⟩

theorem Safe.mono (p : Safe c T F X G) (sub : T ⊆ S) : Safe c S F X G := by
  obtain ⟨f,m,i,a,e⟩ := p
  exact ⟨f,fun x h => sub (m x h),i,a,e⟩

end Rainbow
