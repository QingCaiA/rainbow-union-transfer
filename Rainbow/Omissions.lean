import Rainbow.GemDegree

/-! The cost of missing small edges to a layer of star centres.
An exceptional spine spends a frequently occurring colour at its first
endpoint. Its second list is used in the opposite summation direction. -/
open Finset
namespace Rainbow.Gem
open Rainbow.Book

variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W : Finset V} {B : Finset C} {b A q m a s : ℕ} {x v : V} {i : C}
open scoped Classical
variable {o : C}

omit [DecidableEq V] in
private lemma freq_cap {D : V → Finset C} (small : ∀ x ∈ T, (D x).card ≤ q)
    (hi : T.card ≤ m*a) (pa : 0 < a) :
    (popular T D a).card ≤ m*q := by
  have e := pop_bound T D a small
  apply Nat.le_of_mul_le_mul_right _ pa
  linarith only [e,Nat.mul_le_mul_right q hi,Nat.zero_le (popular T D a).card]

noncomputable def lists (P : Relaxed c S o q s) (T : Finset V) (a : ℕ) (x : V) :=
  popular T (P.L x) a

lemma short_lists (P : Relaxed c S o q s) (sub : T ⊆ S) (hx : x ∈ S)
    (hi : T.card ≤ m*a) (pa : 0 < a) : (lists P T a x).card ≤ m*q :=
  freq_cap (fun _ h => P.size x hx _ (sub h)) hi pa

private def Expensive (P : Relaxed c S o q s) (T : Finset V) (a : ℕ) (x v : V) :=
  ∃ j ∈ popular T (fun z => P.J z v) a, a < (nbr c T {j} x).card

private lemma expensive_count (H : Caps c S B b A) (P : Relaxed c S o q s)
    (sub : T ⊆ S) (hv : v ∈ S) (hi : T.card ≤ m*a) (pa : 0 < a) (ha : A ≤ a*s) :
    count S (fun x => Expensive P T a x v) ≤ (m*2)*(2*s) := by
  let D := popular T (fun z => P.J z v) a
  have d : D.card ≤ m*2 := freq_cap (fun _ h => P.shortJ _ (sub h) v hv) hi pa
  let E (j : C) := sel S fun x => a < (nbr c T {j} x).card
  have e (j : C) (_hj : j ∈ D) : (E j).card ≤ 2*s := by
    have cap := cap_many H sub (show E j ⊆ S from fun _ h => (mem_sel.mp h).1)
      j (m := a) (fun _ h => (mem_sel.mp h).2.le)
    apply Nat.le_of_mul_le_mul_right _ pa
    linarith only [cap,ha]
  have su : sel S (fun x => Expensive P T a x v) ⊆ D.biUnion E := by
    intro x hx
    obtain ⟨sx,j,hj,ex⟩ := mem_sel.mp hx
    exact mem_biUnion.mpr ⟨j,hj,mem_sel.mpr ⟨sx,ex⟩⟩
  exact (card_le_card su).trans ((card_biUnion_le_card_mul D E _ e).trans
    (Nat.mul_le_mul_right _ d))

private lemma dichotomy (H : Caps c S B b A) (P : Relaxed c S o q s)
    (sub : T ⊆ S) (hx : x ∈ S) (hv : v ∈ S)
    (big : Star c T a v i) (pa : 0 < a)
    (lim : Limited c S o a) (available : (nbr c S {o} v).card ≤ s)
    (rare : count T (fun z => v ∈ P.Z x z) ≤ a)
    (xv : x ≠ v) (ne : c x v ≠ i) (miss : c x v ∉ lists P T a x) :
    i ∈ lists P T a x ∨ Expensive P T a x v := by
  by_contra! no
  let g (z : V) := x ≠ z ∧ c x z ∈ P.J x v ∧ c x z ∈ P.J z v
  have few : count T g ≤ 2*a := by
    refine le_trans (by_label T (P.J x v) g (c x) a (fun _ _ h => h.2.1) ?_)
      (Nat.mul_le_mul_right _ (P.shortJ x hx v hv))
    intro j _
    by_cases h : j ∈ popular T (fun z => P.J z v) a
    · apply le_trans _ (le_of_not_gt (fun u => no.2 ⟨j,h,u⟩))
      apply card_le_card
      intro z hz
      obtain ⟨tz,⟨xz,_,_⟩,eq⟩ := mem_sel.mp hz
      exact mem_nbr.mpr ⟨tz,xz,mem_singleton.mpr eq⟩
    apply le_trans _ (le_of_not_gt (mt mem_pop.mpr h))
    apply smaller
    rintro z _ ⟨⟨_,_,e⟩,rfl⟩
    exact e
  let F (d : C) := sel T fun z => d ∈ P.L x z
  have f (d : C) (hd : d ∉ lists P T a x) : (F d).card ≤ a :=
    le_of_not_gt (mt mem_pop.mpr hd)
  let D := nbr c S {o} x ∪ sel T (fun z => v ∈ P.Z x z)
  have dd : D.card ≤ a+a := (card_union_le _ _).trans (Nat.add_le_add (lim x hx) rare)
  have su : nbr c T {i} v ⊆ D ∪ insert x ((F (c x v) ∪ F i) ∪ sel T g) := by
    intro z hz
    obtain ⟨tz,vz,eq⟩ := mem_nbr.mp hz
    by_cases e : z ∈ D
    · exact mem_union_left _ e
    apply mem_union_right
    by_cases xz : x = z
    · exact mem_insert.mpr (.inl xz.symm)
    apply mem_insert_of_mem
    have live : c x z ≠ o := fun u =>
      e (mem_union_left _ (mem_nbr.mpr ⟨sub tz,xz,mem_singleton.mpr u⟩))
    have hit := P.hit x hx z (sub tz) v hv xv vz.symm live available
      (fun u => e (mem_union_right _ (mem_sel.mpr ⟨tz,u⟩)))
    rw [H.sym z v,mem_singleton.mp eq] at hit
    rcases hit with h|h|h|h
    · exact (ne h).elim
    · exact mem_union_left _ (mem_union_left _ (mem_sel.mpr ⟨tz,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_sel.mpr ⟨tz,h⟩))
    · exact mem_union_right _ (mem_sel.mpr ⟨tz,xz,h⟩)
  have bound := (card_le_card su).trans ((card_union_le _ _).trans
    (Nat.add_le_add dd ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (f _ miss) (f _ no.1))) few)) _))))
  unfold Book.Star at big
  omega

/-- The omission budget sums over *all* possible external vertices x. -/
theorem unlisted [Fintype C] (H : Caps c S B b A) (P : Relaxed c S o q s)
    (sub : T ⊆ S) (sw : W ⊆ T) (big : ∀ v ∈ W, ∃ i, Star c T a v i)
    (hi : T.card ≤ m*a) (ab : b ≤ a) (ha : A ≤ a*s)
    (lim : Limited c S o b) (available : ∀ v ∈ W, (nbr c S {o} v).card ≤ s) :
    (∑ x ∈ S, count W (fun v => x ≠ v ∧ c x v ∈ B ∧ c x v ∉ lists P T a x))
      ≤ S.card*(m*(q+5)*s) := by
  let r (v : V) := if h : v ∈ W then (big v h).choose else c v v
  have large : ∀ v ∈ W, Star c T a v (r v) := fun v hv => by
    simpa only [r,dif_pos hv] using (big v hv).choose_spec
  have ws := sw.trans sub
  have pa := H.pos.trans ab
  let f (x v : V) := r v ∈ lists P T a x
  let g := Expensive P T a
  have fc (x : V) (hx : x ∈ S) : count W (f x) ≤ m*q*s := by
    apply le_trans _ (Nat.mul_le_mul_right _ (short_lists P sub hx hi pa))
    apply by_label W (lists P T a x) (f x) r s (fun _ _ h => h)
    intro j _
    exact (smaller (fun _ _ h => h.2)).trans (star_fiber H sub ws large pa ha j)
  have gc (v : V) (hv : v ∈ W) : count S (fun x => g x v) ≤ (m*2)*(2*s) :=
    expensive_count H P sub (ws hv) hi pa ha
  let h (x v : V) := a < count T (fun z => v ∈ P.Z x z)
  have hc (x : V) (hx : x ∈ S) : count W (h x) ≤ m*s := by
    have e := below (sel W (h x)) a (f := fun v => count T (fun z => v ∈ P.Z x z))
      (fun _ hv => (show a < _ from (mem_sel.mp hv).2).le)
    rw [swap_count _ _ (fun v z => v ∈ P.Z x z)] at e
    have bnd := times T s (f := fun z => count (sel W (h x)) (fun v => v ∈ P.Z x z))
      (fun z hz => (card_le_card (show sel (sel W (h x)) (fun v => v ∈ P.Z x z) ⊆ P.Z x z from
        fun _ Hv => (mem_sel.mp Hv).2)).trans (P.few x hx z (sub hz)))
    apply Nat.le_of_mul_le_mul_right _ pa
    exact (e.trans (bnd.trans (Nat.mul_le_mul_right _ hi))).trans_eq (by ring)
  have step (x : V) (hx : x ∈ S) :
      count W (fun v => x ≠ v ∧ c x v ∈ B ∧ c x v ∉ lists P T a x) ≤
        count W (f x) + count W (g x) + count W (h x) := by
    apply le_trans _ (Nat.add_le_add_right (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro v hv
    obtain ⟨wv,xv,col,miss⟩ := mem_sel.mp hv
    by_cases ex : h x v
    · exact mem_union_right _ (mem_sel.mpr ⟨wv,ex⟩)
    apply mem_union_left
    have nr := not_small H (ws wv) sub (i := r v) (by
      have h := large v wv
      unfold Book.Star at h
      omega)
    have h := dichotomy H P sub hx (ws wv) (large v wv) pa
      (fun z hz => (lim z hz).trans ab) (available v wv) (le_of_not_gt ex) xv (fun e => nr (e ▸ col)) miss
    exact mem_union.mpr (h.imp (fun u => mem_sel.mpr ⟨wv,u⟩) (fun u => mem_sel.mpr ⟨wv,u⟩))
  apply le_trans (sum_le_sum step)
  rw [sum_add_distrib,sum_add_distrib,swap_count S W g]
  have e := (times W _ gc).trans (Nat.mul_le_mul_right _ (card_le_card ws))
  linarith only [e,times S _ fc,times S _ hc]

end Rainbow.Gem
