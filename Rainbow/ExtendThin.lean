import Rainbow.Sparsity
import Rainbow.BookUpper

/-! Relabel a base construction and extend it by monochromatic stars.
Adapted from the book arguments in Exact and BookUpper. -/
open Finset
namespace Rainbow.Gem
open Cuts Realization

variable {k n : ℕ} {X V : Type*} [DecidableEq V] {S : Finset V} {w : Money k}

/-- Simultaneous realization of the quotas and the local palette bound. -/
def Done {V : Type*} [DecidableEq V] (S : Finset V) (w : Money k) :=
  ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
    (∀ j, mass c S {j} = 2*w j) ∧ Thin c S

private theorem rename_thin [Fintype X] [DecidableEq X] (pos : 0 < Fintype.card X)
    (card : S.card = Fintype.card X) (ok : Done (V := X) univ w) : Done S w := by
  let e : ↥S ≃ X := Fintype.equivOfCardEq (by simpa)
  obtain ⟨c,sc,h,sh⟩ := ok
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp pos
  let p (x : V) := if hx : x ∈ S then e ⟨x,hx⟩ else a
  have read (x : V) (hx : x ∈ S) : p x = e ⟨x,hx⟩ := by simp [p,hx]
  have inj : Set.InjOn p ↑S := by
    intro x hx y hy eq
    rw [read x hx,read y hy] at eq
    exact congrArg Subtype.val (e.injective eq)
  let f (x y : V) := c (p x) (p y)
  refine ⟨f,fun _ _ => sc _ _,?_,thin_map sh p (fun _ _ => mem_univ _) inj
    (fun _ _ _ _ => rfl)⟩
  intro j
  rw [← h j,Book.mass_eq]
  have eq : mass f S {j} = ∑ x ∈ S, ∑ y ∈ S, Book.hits j f x y := by
    simp only [mass,pairs,card_filter,sum_product,mem_singleton,Book.hits]
  rw [eq,← Finset.sum_attach,← Fintype.sum_equiv e
    (fun x => ∑ y, Book.hits j c (e x) y) (fun x => ∑ y, Book.hits j c x y) (fun _ => rfl)]
  apply sum_congr rfl
  intro x _
  rw [← Finset.sum_attach]
  apply Fintype.sum_equiv e
  intro y
  simp only [Book.hits,f,read _ x.property,read _ y.property,ne_eq,e.injective.eq_iff,
    Subtype.val_inj]

private lemma grow_thin {x : V} (hx : x ∈ S) (sn : (S.erase x).card = n)
    {i : Fin k} (hi : n ≤ w i) (old : Done (S.erase x) (spend w i n)) : Done S w := by
  obtain ⟨c,sc,counts,sh⟩ := old
  let T := S.erase x
  let d := fun _ _ : V => i
  let g := glue T c d i
  have xy (z : V) : g x z = i := by simp [g,T,glue,d]
  have inside {y z : V} (hy : y ∈ T) (hz : z ∈ T) : g y z = c y z := by simp [g,glue,hy,hz]
  have sym : ∀ u v, g u v = g v u := glue_sym sc (fun _ _ => rfl) T i
  refine ⟨g,sym,?_,thin_grow sh sym (fun _ hy _ hz => inside hy hz) (fun y _ => xy y)⟩
  intro j
  have a := glue_mass (A := T) (B := {x}) (by simp [T]) c d i j
  have he : T ∪ {x} = S := by
    have h : T ∪ {x} = insert x T := by ext y; simp [or_comm]
    rw [h]; exact insert_erase hx
  have he' : mass d {x} {j} = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    rintro ⟨u,v⟩ h
    obtain ⟨a',b',ne,_⟩ := mem_pairs.mp h
    exact ne ((mem_singleton.mp a').trans (mem_singleton.mp b').symm)
  change mass (glue T c d i) S {j} = _
  rw [he,he',card_singleton,mul_one,show T.card = n from sn,counts] at a
  have := refund hi j
  omega

private theorem on_set [Fintype X] [DecidableEq X] (pos : 0 < Fintype.card X)
    (big : 2*k < Fintype.card X)
    (base : ∀ w : Money k, (∑ i,w i) = edges (Fintype.card X) → Done (V := X) univ w)
    (hn : Fintype.card X ≤ n) (sn : S.card = n) (ws : (∑ i,w i) = edges n) : Done S w := by
  induction n, hn using Nat.le_induction generalizing S w with
  | base => exact rename_thin pos sn (base w ws)
  | succ n hn ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have m : 2*k < n := by omega
    rw [stepEdges] at ws
    have z : k*n < ∑ i, w i := by nlinarith [twice n]
    obtain ⟨i,hi⟩ := afford z
    have e : (S.erase x).card = n := by have := card_erase_add_one hx; omega
    have l' : n ≤ w i := by omega
    exact grow_thin hx e l' (ih e (by have := spent l'; omega))

/-- A construction at one sufficiently large order works for every larger order. -/
theorem any_larger {X : Type*} [Fintype X] [DecidableEq X] (hk : 1 ≤ k)
    (big : 2*k < Fintype.card X)
    (base : ∀ w : Money k, (∑ i,w i) = edges (Fintype.card X) → Done (V := X) univ w)
    (hn : Fintype.card X ≤ n) (w : Money k) (hw : (∑ i,w i) = n.choose 2) :
    Done (V := Fin n) univ w := by
  have pos := lt_trans (Nat.mul_pos (by decide : 0 < 2) hk) big
  exact on_set pos big base hn (by simp) hw

end Rainbow.Gem
