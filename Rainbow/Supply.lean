import Rainbow.Hot

/-! Choose the obstruction *after* fixing the missing-degree cutoff. -/
open Finset
namespace Rainbow.Gem
open Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S : Finset V} {o : C} {x y : V} {t q : ℕ}

/-- Both applications share this interface. -/
theorem build (J : V → V → Finset C) (short : ∀ x ∈ S, ∀ z ∈ S, (J x z).card ≤ 2)
    (get : ∀ s x y, x ∈ S → y ∈ S → c x y ≠ o →
      ∃ (D : Finset C) (Z : Finset V), D.card ≤ q ∧ Z.card ≤ s ∧
      ∀ z, Valid c S o x y z → (nbr c S {o} z).card ≤ s → z ∉ Z →
      c x z ∈ D ∨ c y z ∈ D ∨ (c x y ∈ J x z ∧ c x y ∈ J y z)) :
    Supply c S o (q+2) := by
  classical
  intro s
  have ex (x y) : ∃ (D : Finset C) (Z : Finset V), D.card ≤ q ∧ Z.card ≤ s ∧
      (x ∈ S → y ∈ S → c x y ≠ o → ∀ z, Valid c S o x y z →
       (nbr c S {o} z).card ≤ s → z ∉ Z →
       c x z ∈ D ∨ c y z ∈ D ∨ (c x y ∈ J x z ∧ c x y ∈ J y z)) := by
    by_cases h : x ∈ S ∧ y ∈ S ∧ c x y ≠ o
    · obtain ⟨D,Z,r,l,g⟩ := get s x y h.1 h.2.1 h.2.2
      exact ⟨D,Z,r,l,fun _ _ _ => g⟩
    exact ⟨∅,∅,by simp,by simp,fun a b d => (h ⟨a,b,d⟩).elim⟩
  choose D Z h using ex
  refine ⟨fun x y => insert o (insert (c x y) (D x y)),J,Z,?_,short,
    fun x _ y _ => (h x y).2.1,?_⟩
  · intro x _ y _
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right (h x y).1 _)) _)
  intro x hx y hy z hz xz yz live low ok
  by_contra! no
  simp only [mem_insert,not_or] at no
  have v : Valid c S o x y z := ⟨⟨xz,yz,no.1,no.2.1.2.1,no.2.2.1.2.1⟩,
    hz,no.2.1.1,no.2.2.1.1⟩
  rcases (h x y).2.2 hx hy live z v low ok with j|j|j
  · exact no.2.1.2.2 j
  · exact no.2.2.1.2.2 j
  · exact no.2.2.2 j.1 j.2

theorem gem_lists (sc : ∀ x y, c x y = c y x) (bad : ¬ Safe c S {o} univ (square 5)) :
    Supply c S o 10 := by
  classical
  have may (x z : V) : ∃ J : Finset C, J.card ≤ 2 ∧
      ∀ y, x ∈ S → y ∈ S → c x y ≠ o → Flexible c S o x y z →
        Valid c S o x y z → c x y ∈ J := by
    by_cases h : ∃ y, x ∈ S ∧ y ∈ S ∧ c x y ≠ o ∧ Flexible c S o x y z ∧ Valid c S o x y z
    · obtain ⟨y,hx,hy,l,p,g⟩ := h
      refine ⟨{c x y,c y z},(card_insert_le _ _).trans (by simp),?_⟩
      intro u _ hu k r m
      simpa only [mem_insert,mem_singleton] using compare_spines sc bad hx hy l p g hu k r m
    exact ⟨∅,by simp,fun y a b l p g => (h ⟨y,a,b,l,p,g⟩).elim⟩
  choose J hJ using may
  apply build (q := 8) J (fun x _ z _ => (hJ x z).1)
  intro s x y hx hy live
  by_cases fail : ∃ v, Valid c S o x y v ∧ (nbr c S {o} v).card ≤ s ∧ ¬ Flexible c S o x y v
  · obtain ⟨v,p,low,no⟩ := fail
    unfold Flexible at no
    push_neg at no
    obtain ⟨F,f,g⟩ := no
    refine ⟨insert (c x v) F,nbr c S {o} v,(card_insert_le _ _).trans (by omega),low,?_⟩
    intro z q _ ok
    by_contra! lost
    simp only [mem_insert,not_or] at lost
    have ne : v ≠ z := fun e => lost.1.1 (by rw [e])
    exact ok (mem_nbr.mpr ⟨q.2.1,ne,mem_singleton.mpr (g z q lost.1.2 lost.2.1.2)⟩)
  refine ⟨∅,∅,by simp,by simp,?_⟩
  intro z v low _
  have p : Flexible c S o x y z := Classical.byContradiction fun h => fail ⟨z,v,low,h⟩
  refine .inr (.inr ⟨(hJ x z).2 y hx hy live p v,?_⟩)
  rw [sc x y]
  exact (hJ y z).2 x hy hx (by rw [sc y x];exact live) (flip sc p) (rev sc v)

private def Bundle (c : V → V → C) (S : Finset V) (o : C) (x y : V) (t : ℕ) :=
  ∃ f : Fin t → V, (∀ i, Valid c S o x y (f i)) ∧
    ∀ i j, i ≠ j → Disjoint (inks c x y (f i)) (inks c x y (f j))

omit [DecidableEq V] in
private lemma appendPage {f : Fin t → V} (p : ∀ i, Valid c S o x y (f i))
    (d : ∀ i j, i ≠ j → Disjoint (inks c x y (f i)) (inks c x y (f j)))
    (u : Valid c S o x y v) (g : ∀ i, Disjoint (inks c x y v) (inks c x y (f i))) :
    Bundle c S o x y (t+1) := by
  let k : Fin (t+1) → V := Fin.cases v f
  refine ⟨k,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact u
    | succ j => simpa [k] using p j
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun h => (h rfl).elim
  · rename_i j; intro _; simpa [k] using g j
  · rename_i i; intro _; simpa [k] using (g i).symm
  · rename_i i j
    intro h
    simpa [k] using d i j (fun eq => h (congrArg Fin.succ eq))

omit [DecidableEq V] in
private lemma blockPages (bad : ¬ Bundle c S o x y t) :
    ∃ L : Finset C, L.card ≤ 2*(t-1) ∧ ∀ v, Valid c S o x y v → c x v ∈ L ∨ c y v ∈ L := by
  induction t with
  | zero => exact (bad ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩).elim
  | succ t ih =>
    by_cases h : Bundle c S o x y t
    · obtain ⟨f,p,d⟩ := h
      let F := fun i => inks c x y (f i)
      refine ⟨univ.biUnion F,?_,?_⟩
      · apply le_trans (card_biUnion_le_card_mul univ F 2 (fun i _ => by
          simp [F,inks,(p i).1.diff]))
        simp [mul_comm]
      · intro v hv
        by_contra! n'
        apply bad
        refine appendPage p d hv (fun i => disjoint_left.mpr ?_)
        intro a ha e
        have u : a ∈ univ.biUnion F := mem_biUnion.mpr ⟨i,mem_univ _,e⟩
        simp only [inks,mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact n'.1 u
        · exact n'.2 u
    obtain ⟨L,b',g⟩ := ih h
    exact ⟨L,by omega,g⟩


theorem book_lists (sc : ∀ x y, c x y = c y x) (bad : ¬ Safe c S {o} univ (adj t)) :
    Supply c S o (2*(t-1)+2) := by
  apply build (q := 2*(t-1)) (fun _ _ => ∅) (by simp)
  intro s x y hx hy live
  by_cases e : x = y
  · exact ⟨∅,∅,by simp,by simp,fun z p => (p.1.diff (by rw [e])).elim⟩
  have no : ¬ Bundle c S o x y t := by
    rintro ⟨f,p,d⟩
    exact bad (pack_safe sc e hx hy live (f := f) (fun i => (p i).1) (fun i => (p i).2) d)
  obtain ⟨L,k,h⟩ := blockPages no
  exact ⟨L,∅,k,by simp,fun z p _ _ => (h z p).imp_right Or.inl⟩

end Rainbow.Gem
