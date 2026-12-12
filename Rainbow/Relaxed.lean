import Rainbow.Holes

/-! The exceptional set depends on the spine and on the current degree cutoff. -/
open Finset
namespace Rainbow.Gem
open Book

structure Relaxed {V C : Type*} [DecidableEq V] [DecidableEq C]
    (c : V → V → C) (S : Finset V) (o : C) (q s : ℕ) where
  L : V → V → Finset C
  J : V → V → Finset C
  Z : V → V → Finset V
  size : ∀ x ∈ S, ∀ y ∈ S, (L x y).card ≤ q
  shortJ : ∀ x ∈ S, ∀ z ∈ S, (J x z).card ≤ 2
  few : ∀ x ∈ S, ∀ y ∈ S, (Z x y).card ≤ s
  hit : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → y ≠ z → c x y ≠ o →
    (nbr c S {o} z).card ≤ s → z ∉ Z x y →
    c x z = c y z ∨ c x z ∈ L x y ∨ c y z ∈ L x y ∨
      (c x y ∈ J x z ∧ c x y ∈ J y z)

def Supply {V C : Type*} [DecidableEq V] [DecidableEq C]
    (c : V → V → C) (S : Finset V) (o : C) (q : ℕ) := ∀ s, Nonempty (Relaxed c S o q s)

end Rainbow.Gem
