import Rainbow.GridCosts
/-! A symmetric comparison of two selected small edges. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}
variable [Fintype C] {r : V → C} {a : ℕ}
variable {E : Finset (V × V)} {F : Frame c S T B b A a s o} {d : ℕ} {e f : V × V}

lemma union_cost {I : Type*} (U : Finset I) (p q' : I → Prop) :
    count U (fun f => p f ∨ q' f) ≤ count U p + count U q' := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro f hf
  obtain ⟨a',b'⟩ := mem_sel.mp hf
  exact mem_union.mpr (b'.imp (fun h => mem_sel.mpr ⟨a',h⟩) (fun h => mem_sel.mpr ⟨a',h⟩))

def Clash (c : V → V → C) (r : V → C) (E : Finset (V × V)) (b A : ℕ) (o : C) (e f : V × V) :=
  (e.2 ≠ f.2 ∧ c e.2 f.2 = o) ∨ c e.2 f.1 ≠ r f.1 ∨ r f.1 = r e.1 ∨ c e.2 f.2 = r f.1 ∨
  c f.2 f.1 = c e.2 e.1 ∨ f.2 = e.2 ∨
  (Grid.Thin E b A f.2 ∧ f.2 ≠ e.2 ∧ c e.2 f.2 = c e.2 e.1) ∨
  (¬ Grid.Thin E b A e.2 ∧ e.2 ≠ f.2 ∧ c e.2 f.2 = c f.2 f.1)

namespace Grid
variable (G : Grid F W r E d)
include G

lemma cost (he : e ∈ E) : count E (Clash c r E b A o e) ≤ 30000*a*d := by
  have last : count E (fun f => ¬ Thin E b A e.2 ∧ e.2 ≠ f.2 ∧ c e.2 f.2 = c f.2 f.1) ≤
      20000000*a*s + 96*A := by
    by_cases h : Thin E b A e.2
    · simp [count,sel,h]
    · exact (smaller fun _ _ k => k.2).trans (G.thick_cost he h)
  have dead : count E (fun f => e.2 ≠ f.2 ∧ c e.2 f.2 = o) ≤ 24*A := by
    apply le_trans (G.lift_right (fun z => e.2 ≠ z ∧ c e.2 z = o))
    have l : count T (fun z => e.2 ≠ z ∧ c e.2 z = o) ≤ (nbr c S {o} e.2).card := by
      apply card_le_card
      intro z hz
      obtain ⟨tz,ne,eq⟩ := mem_sel.mp hz
      exact mem_nbr.mpr ⟨F.sub tz,ne,mem_singleton.mpr eq⟩
    linarith only [Nat.mul_le_mul_right b l,F.narrow _ (F.sub (G.right he))]
  have p := G.deviation he
  have u := G.red_again (r e.1)
  have v := G.spine_red e.2
  have w := G.repeat_color (c e.2 e.1)
  have z := G.columns (G.right he)
  have t := G.thin_cost he
  unfold Clash
  apply le_trans ((union_cost _ _ _).trans (Nat.add_le_add dead
    ((union_cost _ _ _).trans (Nat.add_le_add p
    ((union_cost _ _ _).trans (Nat.add_le_add u
      ((union_cost _ _ _).trans (Nat.add_le_add v
        ((union_cost _ _ _).trans (Nat.add_le_add w
          ((union_cost _ _ _).trans (Nat.add_le_add z
            ((union_cost _ _ _).trans (Nat.add_le_add t last))))))))))))))
  linarith only [F.budget,F.ab,Nat.mul_le_mul_left a G.wide,
    Nat.mul_le_mul_left a F.sp,Nat.zero_le (a*s)]

lemma disjoint_sides (he : e ∈ E) (hf : f ∈ E) : e.2 ≠ f.1 := by
  intro h
  have a' := G.light he (r f.1)
  rw [h] at a'
  have g := G.big _ (G.good f hf).1
  unfold Star at g
  omega

omit G in
lemma free_tip (F : Frame c S T B b A a s o)
    (ef : ¬ Clash c r E b A o e f) (fe : ¬ Clash c r E b A o f e) :
    c e.2 e.1 ≠ c e.2 f.2 ∧ c e.2 f.1 = r f.1 ∧ c e.2 f.2 ≠ r f.1 ∧
    c f.2 f.1 ≠ c e.2 e.1 ∧ r f.1 ≠ r e.1 := by
  simp only [Clash,not_or,not_not] at ef fe
  replace ef := ef.2
  replace fe := fe.2
  refine ⟨?_,ef.1,ef.2.2.1,ef.2.2.2.1,ef.2.1⟩
  intro eq
  by_cases h : Thin E b A f.2
  · exact ef.2.2.2.2.2.1 ⟨h,ef.2.2.2.2.1,eq.symm⟩
  exact fe.2.2.2.2.2.2 ⟨h,ef.2.2.2.2.1,(F.H.sym _ _).trans eq.symm⟩

lemma compare_edges (he : e ∈ E) (hf : f ∈ E) :
    Clash c r E b A o e f ∨ Clash c r E b A o f e := by
  by_contra! bad
  obtain ⟨ne,vr,sp,dc,rr⟩ := free_tip F bad.1 bad.2
  obtain ⟨nf,wr,sq,_,_⟩ := free_tip F bad.2 bad.1
  rw [F.H.sym f.2 e.2] at nf sq
  have gn := G.color he
  have hn := G.color hf
  have ge := G.red he
  have gr := G.red hf
  have live (k : V × V) (hk : k ∈ E) : r k.1 ≠ o := by
    intro j
    have p := G.big _ (G.good k hk).1
    rw [j] at p
    have l : (nbr c T {o} k.1).card ≤ b :=
      (card_le_card (filter_subset_filter _ F.sub)).trans (F.lim _ (F.sub (G.left hk)))
    unfold Star at p
    have := F.ab
    omega
  have diff : e.2 ≠ f.2 := by
    intro h
    exact ge (by rw [← wr,← h];exact gn)
  have spine : c e.2 f.2 ≠ o := fun h => bad.1 (.inl ⟨diff,h⟩)
  have u := F.I e.2 (F.sub (G.right he)) f.2 (F.sub (G.right hf))
    e.1 (F.sub (G.left he)) f.1 (F.sub (G.left hf))
    (G.apart he).symm (G.disjoint_sides hf he) (G.disjoint_sides he hf) (G.apart hf).symm
    (by rw [wr]; intro l; exact ge (l ▸ gn)) ne (by rw [wr]; exact sq.symm)
    (by rw [vr]; intro l; exact gr (l.symm ▸ hn)) (by rw [vr]; exact sp.symm) nf
    spine (fun h => F.out (h ▸ gn)) (wr.trans_ne (live _ he))
    (vr.trans_ne (live _ hf)) (fun h => F.out (h ▸ hn))
  rw [vr,wr] at u
  rcases u with h|h|h|h
  · exact gr (h ▸ gn)
  · exact dc h.symm
  · exact rr h.symm
  · exact ge (h.symm ▸ hn)

/-- Count both orientations of a pair of selected incidences. -/
theorem impossible : False := by
  let R := Clash c r E b A o
  have h (e : V × V) (he : e ∈ E) : E.card ≤ count E (R e) + count E (fun f => R f e) :=
    split_count _ _ fun _ hf => G.compare_edges he hf
  have u := below E _ h
  rw [sum_add_distrib,← swap_count E E R] at u
  have p : 0 < a*d := Nat.mul_pos F.pos (lt_of_lt_of_le
    (Nat.mul_pos (by decide) F.sp) G.wide)
  have ep : 0 < E.card := lt_of_lt_of_le (by linarith only [p] : 0 < 1000000*a*d) G.size
  have up : E.card ≤ 2*(30000*a*d) := by
    apply Nat.le_of_mul_le_mul_left _ ep
    have g : (∑ i ∈ E, count E (R i)) ≤ E.card*(30000*a*d) :=
      times E _ fun i hi => G.cost hi
    linarith only [g,u]
  linarith only [G.size,up,p]
end Grid

theorem delete_step (F : Frame c S T B b A a s o) :
    ∃ v ∈ T, (nbr c T B v).card ≤ 20000000000*s := by
  by_contra! high
  obtain ⟨_,_,_,_,G⟩ := select_grid F high
  exact G.impossible

end Rainbow.Book
