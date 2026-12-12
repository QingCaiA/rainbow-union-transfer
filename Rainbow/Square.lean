import Rainbow.Graph

namespace Rainbow.Gem

/-- Zero-based indices. All edges at distance one or two. -/
def square (n : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ i.val ≤ j.val+2 ∧ j.val ≤ i.val+2

end Rainbow.Gem
