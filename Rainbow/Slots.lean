import Rainbow.Allocate
import Rainbow.Paired

/-! A grouped incidence system with predetermined row degrees. -/

open Finset
namespace Rainbow.Gem
open Book Cuts
open scoped Classical

abbrev Left (t h K k : ℕ) := Points t K ⊕ ((Fin h × Fin (2*h)) ⊕ (Fin k × Fin t))
abbrev Right (t h k : ℕ) := Columns t h ⊕ Fin k
abbrev GroupId (t h k : ℕ) := Fin t ⊕ (Fin h ⊕ Fin k)

variable {t h K k : ℕ}

noncomputable def u : Left t h K k → GroupId t h k :=
  Sum.elim (fun x => .inl x.1)
    (Sum.elim (fun x => .inr (.inl x.1)) (fun x => .inr (.inr x.1)))

noncomputable def tiny (w : Money k) (H : ℕ) (i : Fin k) := if w i < H then w i else 0

private noncomputable def bucket (ht : 1 ≤ t) (hk : k ≤ t*h) (i : Fin k) : Fin h :=
  ⟨i.val/t,(Nat.div_lt_iff_lt_mul ht).mpr (by rw [Nat.mul_comm]; exact i.isLt.trans_le hk)⟩

noncomputable def v (w : Money k) (ht : 1 ≤ t) (hk : k ≤ t*h) : Right t h k → GroupId t h k :=
  Sum.elim (fun y => .inl y.1) (fun i =>
    if tiny w (2*h) i < t then .inr (.inr i) else .inr (.inl (bucket ht hk i)))

private lemma private_size (w : Money k) (ht : 1 ≤ t) (hk : k ≤ t*h) (i : Fin k) :
    count univ (fun y => v w ht hk y = .inr (.inr i)) ≤ 1 := by
  apply card_le_one.mpr
  have eq (y : Right t h k) (e : v w ht hk y = .inr (.inr i)) : y = .inr i := by
    rcases y with y|z
    · cases e
    simp only [v,Sum.elim_inr] at e
    split at e
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj e))
    simp at e
  exact fun y hy z hz => (eq y (mem_sel.mp hy).2).trans (eq z (mem_sel.mp hz).2).symm

private lemma bucket_size (w : Money k) (ht : 1 ≤ t) (hk : k ≤ t*h) (z : Fin h) :
    count univ (fun y => v w ht hk y = .inr (.inl z)) ≤ t := by
  let f : Right t h k → ℕ := Sum.elim (fun _ => 0) (fun i => i.val % t)
  have value (y : Right t h k) (e : v w ht hk y = .inr (.inl z)) :
      ∃ i : Fin k, y = .inr i ∧ i.val/t = z.val := by
    rcases y with y|i
    · cases e
    simp only [v,Sum.elim_inr] at e
    split at e
    · simp at e
    exact ⟨i,rfl,congrArg Fin.val (Sum.inl.inj (Sum.inr.inj e))⟩
  apply le_trans _ (card_range t).le
  apply card_le_card_of_injOn f
  · intro y hy
    obtain ⟨i,rfl,_⟩ := value y (mem_sel.mp hy).2
    exact mem_range.mpr (Nat.mod_lt _ ht)
  intro y hy x hx eq
  obtain ⟨i,rfl,hi⟩ := value y (mem_sel.mp hy).2
  obtain ⟨j,rfl,hj⟩ := value x (mem_sel.mp hx).2
  change i.val % t = j.val % t at eq
  have a := Nat.mod_add_div i.val t
  rw [eq,hi,← hj,Nat.mod_add_div] at a
  exact congrArg Sum.inr (Fin.ext a.symm)

/-- A small column can pay for every other column in its own group. -/
theorem v_small (w : Money k) (ht : 1 ≤ t) (hk : k ≤ t*h) (i : Fin k) :
    count univ (fun y => v w ht hk y = v w ht hk (.inr i)) ≤ tiny w (2*h) i + 1 := by
  rw [v,Sum.elim_inr]
  split
  · exact (private_size w ht hk i).trans (by omega)
  exact (bucket_size w ht hk _).trans (by omega)

/-- The largest fibres are the primary groups with their two columns per row. -/
theorem v_bound (w : Money k) (ht : 1 ≤ t) (hk : k ≤ t*h) (th : t ≤ h)
    (g : GroupId t h k) : count univ (fun y => v w ht hk y = g) ≤ 2*h := by
  rcases g with i | (z | j)
  · have empty (j : Fin k) : v w ht hk (.inr j) ≠ .inl i := by
      rw [v,Sum.elim_inr]; split <;> simp
    unfold count sel
    rw [card_filter,Fintype.sum_sum_type]
    simp only [empty,if_false,sum_const_zero,add_zero]
    simp only [Columns,Fintype.sum_prod_type,Fintype.sum_bool,v,Sum.elim_inl,Sum.inl.injEq]
    rw [sum_comm]
    simp [sum_add_distrib,mul_comm]
  · exact (bucket_size w ht hk z).trans (by omega)
  exact (private_size w ht hk j).trans (by omega)

private lemma extra_capacity (w : Money k) (ht : 1 ≤ t) (hk : k ≤ t*h) (i : Fin k)
    (K : ℕ) : tiny w (2*h) i ≤ count (univ : Finset (Left t h K k))
      (fun x => u x = v w ht hk (.inr i)) := by
  rw [v,Sum.elim_inr]
  split
  · rename_i lt
    have n : t = (univ : Finset (Fin t)).card := by simp
    refine lt.le.trans (n.le.trans ?_)
    apply card_le_card_of_injOn (fun z => Sum.inr (Sum.inr (i,z)))
    · intro z _
      exact mem_sel.mpr ⟨mem_univ _,rfl⟩
    intro z _ z' _ eq
    exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))).2
  have n : 2*h = (univ : Finset (Fin (2*h))).card := by simp
  have le : tiny w (2*h) i ≤ 2*h := by unfold tiny; split <;> omega
  refine le.trans (n.le.trans ?_)
  apply card_le_card_of_injOn (fun z => Sum.inr (Sum.inl (bucket ht hk i,z)))
  · intro z _
    exact mem_sel.mpr ⟨mem_univ _,rfl⟩
  intro z _ z' _ eq
  exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj eq))).2

private noncomputable def useMain (B : Rows t h → Finset (Fin K)) (x : Left t h K k)
    (y : Columns t h) : Prop :=
  Sum.elim (fun z => z.1 = y.1 ∧ ((z.2 ∈ B (y.1,y.2.1)) ↔ y.2.2 = true)) (fun _ => False) x

private noncomputable def initial (h : ℕ) (x : Left t h K k) : ℕ :=
  Sum.elim (fun _ => h) (fun _ => 0) x

private lemma main_degrees (B : Rows t h → Finset (Fin K)) (x : Left t h K k) :
    count univ (useMain B x) = initial h x := by
  unfold count sel
  rw [card_filter]
  rcases x with x|x
  · simp only [Columns,Fintype.sum_prod_type,Fintype.sum_bool,initial,Sum.elim_inl]
    have each (i : Fin t) (j : Fin h) :
        (if useMain B (.inl x : Left t h K k) (i,j,true) then 1 else 0) +
          (if useMain B (.inl x : Left t h K k) (i,j,false) then 1 else 0) =
        if i = x.1 then (1 : ℕ) else 0 := by
      by_cases e : i = x.1 <;> by_cases m : x.2 ∈ B (i,j) <;>
        simp [useMain,m,e,eq_comm] at * <;> split <;> simp
    simp_rw [each]
    rw [sum_comm]
    simp
  simp [useMain,initial]

private lemma main_charges (B : Rows t h → Finset (Fin K)) (i : Fin t) (z : Fin h) (k : ℕ) :
    count (univ : Finset (Left t h K k)) (fun x => useMain B x (i,z,true)) = (B (i,z)).card ∧
    count (univ : Finset (Left t h K k)) (fun x => useMain B x (i,z,false)) =
      K - (B (i,z)).card := by
  have f (g : Fin K → Prop) :
      (∑ p : Points t K, if p.1 = i ∧ g p.2 then (1 : ℕ) else 0) =
      count univ g := by
    simp only [Points,Fintype.sum_prod_type]
    rw [sum_comm]
    unfold count sel
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : g x <;> simp [h]
  unfold count sel
  simp only [card_filter,Fintype.sum_sum_type,useMain,Sum.elim_inl,Sum.elim_inr,iff_true,Bool.false_eq_true,iff_false,
    if_false,sum_const_zero,add_zero]
  have p := f (fun x => x ∈ B (i,z))
  have q := f (fun x => x ∉ B (i,z))
  have a : sel univ (fun x => x ∈ B (i,z)) = B (i,z) := by ext; simp [mem_sel]
  have b : sel univ (fun x => x ∉ B (i,z)) = univ \ B (i,z) := by ext; simp [mem_sel]
  unfold count at p q
  rw [a] at p
  rw [b,card_sdiff (subset_univ _),card_univ,Fintype.card_fin] at q
  constructor
  · convert p using 2
    split_ifs <;> rfl
  convert q using 2
  split_ifs <;> rfl

private lemma columns_total (htk : t*h = K) (pr : Right t h k → ℕ) :
    (∑ y : Rows t h, (K + pr (.inl (y.1,y.2,true)) + pr (.inl (y.1,y.2,false)))) =
    K*K + ∑ y : Columns t h, pr (.inl y) := by
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,add_assoc]
  have size : Fintype.card (Rows t h) = K := by simp [Rows,htk]
  rw [size]
  simp only [Rows,Columns,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]

private lemma assign_main (hk : 1 ≤ k) (htk : t*h = K) (big : 64*k ≤ K) (fat : 64*h ≤ K)
    (pr : Right t h k → ℕ) (cap : ∀ y, pr y ≤ 2*h)
    (w' : Money k) (min' : ∀ j, w' j = 0 ∨ 2*h ≤ w' j)
    (total : (∑ j, w' j) = K*K + ∑ y : Columns t h, pr (.inl y)) :
    ∃ (d : Columns t h → Fin k) (B : Rows t h → Finset (Fin K)),
      ∀ j, (∑ y, if d y = j then
        pr (.inl y) + count (univ : Finset (Left t h K k)) (fun x => useMain B x y)
        else 0) = w' j := by
  let a (y : Rows t h) := pr (.inl (y.1,y.2,true))
  let b (y : Rows t h) := pr (.inl (y.1,y.2,false))
  have wide : 4 * (Rectangle.live w').card ≤ (univ : Finset (Rows t h)).card := by
    have m := card_le_card (subset_univ (Rectangle.live w'))
    rw [card_univ,Fintype.card_fin] at m
    simp only [Rows,card_univ,Fintype.card_prod,Fintype.card_fin,htk]
    omega
  obtain ⟨l,r,m,limit,paid⟩ := allocate hk (K := K) (a := a) (b := b)
    (by omega) (by omega) (fun _ _ => cap _) (fun _ _ => cap _) min'
    (total.trans (columns_total htk pr).symm) wide
  have ex (y : Rows t h) : ∃ s : Finset (Fin K), s.card = m y := by
    obtain ⟨s,_,eq⟩ := exists_subset_card_eq (s := (univ : Finset (Fin K))) (n := m y)
      (by simpa using limit y (mem_univ _))
    exact ⟨s,eq⟩
  choose B hb using ex
  let d (y : Columns t h) := if y.2.2 then l (y.1,y.2.1) else r (y.1,y.2.1)
  refine ⟨d,B,fun j => ?_⟩
  rw [paid]
  simp only [Rows,Columns,Fintype.sum_prod_type,Fintype.sum_bool]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  obtain ⟨p,q⟩ := main_charges B i z k
  rw [p,q,hb]
  simp [d,a,b]

private lemma combined (B : Rows t h → Finset (Fin K)) (S : Fin k → Finset (Left t h K k))
    (x : Left t h K k) :
    count univ (Sum.elim (useMain B x) (fun i => x ∈ S i)) =
      initial h x + count univ (fun i => x ∈ S i) := by
  rw [← main_degrees B x]
  unfold count sel
  simp only [card_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

/-- Fix the number of selected positions at each left vertex before the
remaining primary budget is known. In each primary pair exactly one
position per matched left vertex receives the right-hand label. -/
theorem slots (w : Money k) (hk : 1 ≤ k) (ht : 1 ≤ t) (th : t ≤ h)
    (htk : t*h = K) (big : 64*k ≤ K) (fat : 64*h ≤ K)
    (pr : Right t h k → ℕ) (cap : ∀ y, pr y ≤ 2*h)
    (low : ∀ i, pr (.inr i) ≤ tiny w (2*h) i) :
    ∃ D : Left t h K k → ℕ, (∀ x, D x ≤ h+k) ∧
      ∀ w' : Money k, (∀ j, w' j = 0 ∨ 2*h ≤ w' j) →
      (∑ j, w' j) = K*K + (∑ y : Columns t h, pr (.inl y)) →
      ∃ (d : Right t h k → Fin k) (R : Left t h K k → Right t h k → Prop),
        (∀ x y, R x y → u x = v w ht (by omega) y) ∧
        (∀ x, count univ (R x) = D x) ∧
        ∀ j, (∑ y, if d y = j then pr y + count univ (fun x => R x y) else 0) =
          w' j + tiny w (2*h) j := by
  have le : k ≤ t*h := by omega
  let F (i : Fin k) := sel (univ : Finset (Left t h K k)) (fun x => u x = v w ht le (.inr i))
  have choose' (i : Fin k) : ∃ S ⊆ F i, S.card = tiny w (2*h) i - pr (.inr i) :=
    exists_subset_card_eq ((Nat.sub_le _ _).trans (extra_capacity w ht le i K))
  choose S sub size using choose'
  let D (x : Left t h K k) := initial h x + count univ (fun i => x ∈ S i)
  refine ⟨D,?_,?_⟩
  · intro x
    apply Nat.add_le_add
    · cases x <;> simp [initial]
    exact (card_le_card (subset_univ _)).trans (by simp)
  intro w' min' total
  obtain ⟨f,B,pay⟩ := assign_main hk htk big fat pr cap w' min' total
  let d : Right t h k → Fin k := Sum.elim f id
  let R (x : Left t h K k) := Sum.elim (useMain B x) (fun i => x ∈ S i)
  refine ⟨d,R,?_,combined B S,?_⟩
  · rintro x (y|i) hxy
    · rcases x with x|x
      · exact congrArg Sum.inl (show x.1 = y.1 from (show x.1 = y.1 ∧ _ from hxy).1)
      exact False.elim hxy
    exact (mem_sel.mp (sub i hxy)).2
  intro j
  rw [Fintype.sum_sum_type]
  change (∑ y : Columns t h, if f y = j then pr (.inl y) +
      count (univ : Finset (Left t h K k)) (fun x => useMain B x y) else 0) +
    (∑ i, if i = j then pr (.inr i) +
      count univ (fun x => x ∈ S i) else 0) = _
  rw [pay,Fintype.sum_ite_eq']
  have e : sel univ (fun x => x ∈ S j) = S j := by ext; simp [mem_sel]
  unfold count
  rw [e,size]
  have := low j
  omega

end Rainbow.Gem
