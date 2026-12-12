import Rainbow.Assembly

/-! One realization for all large 2-trees, and all large orders. -/
open Filter Finset
namespace Rainbow.Gem
open Book Cuts
variable {k n t : ℕ} {W : Type*}

lemma host_size (hk : 1 ≤ k) (big : 64*k ≤ t^3) :
    2*k < Fintype.card (Host t (t*t) (t^3) k) ∧
    Fintype.card (Host t (t*t) (t^3) k) ≤ 4*(t*t^3+2*t^3) := by
  obtain ⟨a,b⟩ := sizes (k := k) (show t*(t*t) = t^3 by ring)
  unfold Host
  rw [Fintype.card_sum,a,b]
  have e : t*t*(2*(t*t)) = 2*(t*t^3) := by ring
  have lo : k*t ≤ t*t^3 := by
    rw [mul_comm k t]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Local palette control for every legal vector and every sufficiently large order. -/
theorem universal_thin (hk : 4096 ≤ k) (hn : 49152*cubeScale k ≤ n)
    (w : Money k) (hw : (∑ i,w i) = n.choose 2) : Done (V := Fin n) univ w := by
  obtain ⟨t,_,big,up⟩ := Book.parameters k (by omega)
  have ht : 64 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t ≤ 63 by omega) 3
    omega
  obtain ⟨lo,cap⟩ := host_size (by omega : 1 ≤ k) big
  have bd : Fintype.card (Host t (t*t) (t^3) k) ≤ n := by
    apply le_trans cap
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast at up ⊢
    linarith only [up,hn]
  apply any_larger (by omega) lo _ bd w hw
  letI : LinearOrder (Left t (t*t) (t^3) k) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LinearOrder (Right t (t*t) k) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LinearOrder (GroupId t (t*t) k) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact base_case (by omega) ht rfl (by ring) big

end Rainbow.Gem
