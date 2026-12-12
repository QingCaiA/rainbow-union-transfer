import Rainbow.Grid
/-! Bound the exceptions when comparing two incidences. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}
variable [Fintype C] {r : V → C} {a : ℕ}
variable {E : Finset (V × V)} {F : Frame c S T B b A a s o} {d : ℕ} {e f : V × V}
namespace Grid
variable (G : Grid F W r E d)
include G

lemma units : s ≤ a := by
  have ub := (G.lift_right (fun _ => True))
  rw [all_count E (by simp),all_count T (by simp)] at ub
  have b := G.size.trans (ub.trans (Nat.mul_le_mul F.hi (Nat.mul_le_mul_left _ F.ab)))
  apply Nat.le_of_mul_le_mul_left _ F.pos
  linarith only [b,Nat.mul_le_mul_left a G.wide,Nat.zero_le (a*a)]

lemma deviation (he : e ∈ E) :
    count E (fun f => c e.2 f.1 ≠ r f.1) ≤ 17000*a*d := by
  let y := e.2
  have hy := G.right he
  have ex := F.exceptions G.sub G.big hy
  let R := sel W fun v => y ≠ v ∧ c y v ≠ r v ∧ c y v ∉ F.D y
  have sR : R.card ≤ 300*a := ex.trans (Nat.mul_le_mul_left _ G.units)
  have sx : (nbr c T (F.D y) y).card ≤ 1600*(10*a) :=
    (row_palette fun j _ => G.light he j).trans (Nat.mul_le_mul_right _ (F.shortD hy))
  have sub : sel W (fun v => c y v ≠ r v) ⊆ insert y (R ∪ nbr c T (F.D y) y) := by
    intro v hv
    obtain ⟨u,no⟩ := mem_sel.mp hv
    by_cases eq : y = v
    · exact mem_insert.mpr (.inl eq.symm)
    by_cases h : c y v ∈ F.D y
    · exact mem_insert_of_mem (mem_union_right _ (mem_nbr.mpr ⟨G.sub u,eq,h⟩))
    exact mem_insert_of_mem (mem_union_left _ (mem_sel.mpr ⟨u,eq,no,h⟩))
  apply le_trans (G.lift_left (fun v => c y v ≠ r v))
  apply Nat.mul_le_mul_right
  have h := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add sR sx)) _))
  exact h.trans (by have := F.pos; omega)

lemma red_again (i : C) : count E (fun f => r f.1 = i) ≤ a*d := by
  apply le_trans (G.lift_left (fun w => r w = i))
  exact Nat.mul_le_mul_right _
    ((star_fiber F.H F.sub (G.sub.trans F.sub) G.big
      (Nat.mul_pos (by decide) F.pos) F.large_cap i).trans G.units)

lemma spine_red (y : V) :
    count E (fun f => c y f.2 = r f.1) ≤ 20000000*a*s := by
  apply le_trans _ (Nat.mul_le_mul_right s F.hi)
  apply by_label E T _ Prod.snd _ (fun _ hf _ => G.right hf)
  intro x _
  apply le_trans _ (star_fiber F.H F.sub (G.sub.trans F.sub) G.big
    (Nat.mul_pos (by decide) F.pos) F.large_cap (c y x))
  apply card_le_card_of_injOn Prod.fst
  · intro f hf
    obtain ⟨ff,eq,ex⟩ := mem_sel.mp hf
    rw [ex] at eq
    exact mem_sel.mpr ⟨(G.good f ff).1,eq.symm⟩
  · intro i u j h eq
    exact Prod.ext eq ((mem_sel.mp u).2.2.trans (mem_sel.mp h).2.2.symm)

def Thin (E : Finset (V × V)) (b A : ℕ) (y : V) := count E (fun e => e.2 = y)*b ≤ 2*A

lemma thin_cost (he : e ∈ E) :
    count E (fun f => Thin E b A f.2 ∧ f.2 ≠ e.2 ∧ c e.2 f.2 = c e.2 e.1) ≤ 2*A := by
  let U := sel (nbr c S {c e.2 e.1} e.2) (Thin E b A)
  have uc : U.card ≤ b := (card_le_card (show U ⊆ nbr c S {c e.2 e.1} e.2 from
    fun _ h => (mem_sel.mp h).1)).trans (degree_bound F.H.sym
      (F.sub (G.right he)) (F.H.small _ (G.color he)))
  have h : U.card*(2*A/b) ≤ 2*A :=
    (Nat.mul_le_mul_right _ uc).trans (Nat.mul_div_le _ _)
  apply le_trans _ h
  apply by_label E U _ Prod.snd
  · rintro f hf ⟨u,ne,eq⟩
    exact mem_sel.mpr ⟨mem_nbr.mpr ⟨F.sub (G.right hf),ne.symm,mem_singleton.mpr eq⟩,u⟩
  intro x hx
  exact (smaller (fun _ _ u => u.2)).trans
    ((Nat.le_div_iff_mul_le F.H.pos).mpr (mem_sel.mp hx).2)

lemma expensive (i : C) :
    count T (fun x => b ≤ (nbr c S {i} x).card) * (24*b) ≤ 48*A := by
  let U := sel T fun x => b ≤ (nbr c S {i} x).card
  have sub : U ⊆ S := fun _ h => F.sub (mem_sel.mp h).1
  have h := cap_many F.H (Subset.refl S) sub i (m := b) fun _ h => (mem_sel.mp h).2
  change U.card * _ ≤ _
  linarith only [h]

lemma thick_cost (he : e ∈ E) (thick : ¬ Thin E b A e.2) :
    count E (fun f => e.2 ≠ f.2 ∧ c e.2 f.2 = c f.2 f.1) ≤ 20000000*a*s + 96*A := by
  obtain ⟨j,hj⟩ := F.active e.2 (G.right he)
  obtain ⟨u,hu,uy,small⟩ : ∃ u ∈ E, u.2 = e.2 ∧ (nbr c S {j} u.1).card ≤ b := by
    by_contra! no
    let M := sel E fun u => u.2 = e.2
    let L := sel T fun w => b ≤ (nbr c S {j} w).card
    have le : M.card ≤ L.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro u h
        obtain ⟨h',eq⟩ := mem_sel.mp h
        exact mem_sel.mpr ⟨G.left h',(no _ h' eq).le⟩
      · intro i hi l hl g
        exact Prod.ext g ((mem_sel.mp hi).2.trans (mem_sel.mp hl).2.symm)
    have sub : L ⊆ S := fun _ h => F.sub (mem_sel.mp h).1
    exact thick ((Nat.mul_le_mul_right b le).trans
      (cap_many F.H (Subset.refl S) sub j fun _ h => (mem_sel.mp h).2))
  rw [← uy] at hj ⊢
  let i := r u.1
  let Q (k : C) (f : V × V) := b ≤ (nbr c S {k} f.2).card
  have cost (k : C) : count E (Q k) ≤ 48*A :=
    (G.lift_right (fun x => b ≤ (nbr c S {k} x).card)).trans (G.expensive k)
  let d' := c u.2 u.1
  have sub : sel E (fun f => u.2 ≠ f.2 ∧ c u.2 f.2 = c f.2 f.1) ⊆
      sel E (fun f => c f.2 f.1 = d') ∪ (sel E (Q i) ∪ sel E (Q j)) := by
    intro f h
    obtain ⟨hf,ne,eq⟩ := mem_sel.mp h
    by_cases a' : c f.2 f.1 = d'
    · exact mem_union_left _ (mem_sel.mpr ⟨hf,a'⟩)
    by_cases h' : Q i f
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hf,h'⟩))
    have l : Q j f := transfer F.H F.I F.lim F.out F.sub (F.sub (G.left hu))
      (F.sub (G.right hu)) (F.sub (G.right hf)) (G.apart hu).symm ne
      (G.color hu) (by rw [eq]; exact G.color hf) (fun g => a' (eq.symm.trans g))
      (G.big _ (G.good u hu).1) (F.ab.trans (by omega))
      (fun k => (G.light hu k).trans (by omega))
      (le_of_not_ge h') hj small
    exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hf,l⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (G.repeat_color d') ((card_union_le _ _).trans
      ((Nat.add_le_add (cost i) (cost j)).trans (by omega)))))
end Grid
end Rainbow.Book
