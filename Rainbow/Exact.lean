import Rainbow.Paired
open Finset
namespace Rainbow.Book
open Cuts
variable {k n t h K : ℕ} {X Y I : Type*}
set_option linter.unusedSectionVars false

/-- Pair a physical pair of columns with each row of the classical
two-label allocation. The remaining entries are paid by p. -/
theorem exact_host [LinearOrder (Points t K)] [LinearOrder (Columns t h)]
    (hk : 1 ≤ k) (big : 64*k ≤ K) (hh : h ≤ K) (ht : 1 ≤ t)
    (htk : t*h = K) (ht2 : h = t*t)
    {w : Money k} (hw : (∑ i, w i) = edges (t*K+2*K)) :
    ∃ c : (Points t K ⊕ Columns t h) → (Points t K ⊕ Columns t h) → Fin k,
      (∀ x y, c x y = c y x) ∧ (∀ j, mass c univ {j} = 2*w j) ∧ Shield c univ := by
  let v := fun y : Columns t h => y.1
  have ax : Fintype.card (Points t K) = t*K := by simp [Points]
  have by' : Fintype.card (Columns t h) = 2*K := by
    simp [Columns,← mul_assoc,htk,mul_comm K 2]
  have fib (i : Fin t) : (univ.filter fun y => v y = i).card = 2*h := by
    rw [card_filter]
    simp only [Columns,Fintype.sum_prod_type,Fintype.sum_bool,v]
    rw [sum_comm]
    simp [sum_add_distrib,mul_comm]
  obtain ⟨p,q,u,su,eq⟩ := collect hk big hh ht htk ht2 ax v by' (by
    intro i
    convert fib i using 1
    congr 2) hw
  obtain ⟨d,g,shape,hg⟩ := paired hk big htk p u su
  refine ⟨paint p v q g,paint_sym _ _ _ _,?_,protected_paint shape q⟩
  intro j
  have pm := paint_mass p v q g j
  have pm' : mass (paint p v q g) univ {j} =
      2*bill univ (price (fun x : Points t K => x)) p j + 2*bill univ (price v) q j +
      2*(∑ x, ∑ y, if g x y = j then 1 else 0) := by
    convert pm using 1
    unfold mass pairs
    congr 1
    ext e
    simp
  rw [pm',eq]
  have fix : bill univ (rowDue K h) p j + (∑ x, if p x = j then h else 0) =
      bill univ (price (fun x : Points t K => x)) p j +
        ∑ x, if p x = j then 2*K else 0 := by
    unfold bill
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases e : p x = j
    · simp only [e,if_true,rowDue]; omega
    · simp [e]
  linarith only [fix,hg j]

def Ready {V : Type*} [DecidableEq V] (S : Finset V) (w : Money k) :=
  ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
    (∀ j, mass c S {j} = 2*w j) ∧ Shield c S

variable {V : Type*} [DecidableEq V] {S : Finset V} {w : Money k}

theorem rename [Fintype X] [DecidableEq X] (hk : 1 ≤ k)
    (card : S.card = Fintype.card X) (ok : Ready (V := X) univ w) : Ready S w := by
  let e : ↥S ≃ X := Fintype.equivOfCardEq (by simpa)
  obtain ⟨c,sc,h,sh⟩ := ok
  let f (x y : V) := if hx : x ∈ S then
    if hy : y ∈ S then c (e ⟨x,hx⟩) (e ⟨y,hy⟩) else ⟨0,hk⟩ else ⟨0,hk⟩
  have read (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
      f x y = c (e ⟨x,hx⟩) (e ⟨y,hy⟩) := by simp [f,hx,hy]
  refine ⟨f,?_,?_,?_⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [f,hx,hy,sc]
  · intro j
    rw [← h j,mass_eq]
    have eq : mass f S {j} = ∑ x ∈ S, ∑ y ∈ S, hits j f x y := by
      simp only [mass,pairs,card_filter,sum_product,mem_singleton,hits]
    rw [eq,← Finset.sum_attach,← Fintype.sum_equiv e
      (fun x => ∑ y, hits j c (e x) y) (fun x => ∑ y, hits j c x y) (fun _ => rfl)]
    apply sum_congr rfl
    intro x _
    rw [← Finset.sum_attach]
    apply Fintype.sum_equiv e
    intro y
    simp only [hits,read _ x.property _ y.property,ne_eq,e.injective.eq_iff,
      Subtype.val_inj]
  · intro x hx y hy
    obtain ⟨i,j,z⟩ := sh (e ⟨x,hx⟩) (mem_univ _) (e ⟨y,hy⟩) (mem_univ _)
    refine ⟨i,j,?_⟩
    intro u hu
    rw [read x hx y hy,read x hx u hu,read y hy u hu]
    exact z _ (mem_univ _)

theorem base_host (hk : 1 ≤ k) (ht : 1 ≤ t) (big : 64*k ≤ t^3)
    (size : S.card = t*t^3 + 2*t^3) (sum : (∑ i, w i) = edges S.card) : Ready S w := by
  letI : LinearOrder (Points t (t^3)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LinearOrder (Columns t (t*t)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [size] at sum
  apply rename (X := Points t (t^3) ⊕ Columns t (t*t)) hk
  · rw [size]
    simp only [Points,Columns,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  · exact exact_host hk big (by rw [← sq]; exact pow_le_pow_right₀ ht (by decide : 2 ≤ 3))
      ht (by ring : t*(t*t) = t^3) rfl sum
end Rainbow.Book
