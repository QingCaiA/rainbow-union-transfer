import Rainbow.Holes
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}

lemma few_light (sym : ∀ x y, c x y = c y x) (P : Cover c S o q) (sub : T ⊆ S) (lim : Limited c S o b)
    (light : ∀ x ∈ T, ∀ i, (nbr c T {i} x).card ≤ s) :
    T.card ≤ 2+(2*q+1)*s+b := by
  rcases T.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨x,hx⟩ := ne
  let extra := fun y => if y ∈ nbr c S {o} x then T.card else 0
  have step (y : V) (hy : y ∈ T) :
      T.card ≤ 2+2*q*s + count T (fun z => y ≠ z ∧ c x z = c y z) + extra y := by
    by_cases e : c x y = o ∧ x ≠ y
    · have h : y ∈ nbr c S {o} x := mem_nbr.mpr ⟨sub hy,e.2,mem_singleton.mpr e.1⟩
      unfold extra;rw [if_pos h];omega
    apply le_trans _ (Nat.le_add_right _ _)
    let F := P.L x y
    have a : (nbr c T F x).card ≤ q*s := (row_palette fun i _ =>
      light x hx i).trans (Nat.mul_le_mul_right _ (P.size x (sub hx) y (sub hy)))
    have b' : (nbr c T F y).card ≤ q*s := (row_palette fun i _ =>
      light y hy i).trans (Nat.mul_le_mul_right _ (P.size x (sub hx) y (sub hy)))
    apply le_trans _ (Nat.add_le_add_right (show
        (({x,y} : Finset V) ∪ (nbr c T F x ∪ nbr c T F y)).card ≤ 2+2*q*s from
      (card_union_le _ _).trans (by
        have := card_union_le (nbr c T F x) (nbr c T F y)
        have := card_insert_le x ({y} : Finset V)
        rw [card_singleton] at this
        linarith)) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    simp only [mem_union,mem_sel]
    have goal : z ∈ ({x,y} : Finset V) ∪ (nbr c T F x ∪ nbr c T F y) ∨ (y ≠ z ∧ c x z = c y z) := by
      by_cases xz : x = z
      · exact .inl (by simp [xz])
      by_cases yz : y = z
      · exact .inl (by simp [yz])
      by_cases eq : x = y
      · exact .inr ⟨yz,by rw [eq]⟩
      rcases P.hit x (sub hx) y (sub hy) z (sub hz) xz yz (fun h => e ⟨h,eq⟩) with e|e|e
      · exact .inr ⟨yz,e⟩
      · exact .inl (mem_union_right _ (mem_union_left _ (mem_nbr.mpr ⟨hz,xz,e⟩)))
      · exact .inl (mem_union_right _ (mem_union_right _ (mem_nbr.mpr ⟨hz,yz,e⟩)))
    simpa only [mem_union,hz,true_and] using goal
  have u := below T _ step
  have ee : (∑ y ∈ T, extra y) ≤ b*T.card := by
    unfold extra
    rw [sum_ite_mem,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (lim x (sub hx)))
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,count_same sym] at u
  have t' := times T s fun z hz => light z hz (c x z)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show T.Nonempty from ⟨x,hx⟩))
  linarith only [u,t',ee]

/-- Lists at both ends of an edge cost little in aggregate. -/
theorem small_row [Fintype C] (H : Caps c S B b A) (P : Cover c S o q) (out : o ∉ B) (hx : x ∈ S) :
    (nbr c S B x).card ≤ (5*q+4)*b := by
  let U := nbr c S B x
  have hU : U ⊆ S := filter_subset _ _
  let D := P.L x
  have short (y : V) (hy : y ∈ U) : (D y).card ≤ q := P.size x hx y (hU hy)
  let f (y z : V) := y ≠ z ∧ c y z ∈ (univ : Finset C) ∧ c y z ∈ D y ∧ c y z ∈ D z
  let g (y z : V) := y = z ∨ z ∈ nbr c S (D y ∩ B) x ∨ z ∈ nbr c S {c x y} y
  have gc (y : V) (hy : y ∈ U) : count U (g y) ≤ (q+1)*b+1 := by
    have lim := degree_bound H.sym (hU hy) (H.small _ (mem_nbr.mp hy).2.2)
    have low : (nbr c S (D y ∩ B) x).card ≤ q*b :=
      (row_palette fun i hi => degree_bound H.sym hx (H.small _ (mem_inter.mp hi).2)).trans
        (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans (short y hy)))
    have sub : sel U (g y) ⊆ insert y (nbr c S (D y ∩ B) x ∪ nbr c S {c x y} y) := by
      intro z hz
      obtain ⟨_,h⟩ := mem_sel.mp hz
      exact mem_insert.mpr (h.imp Eq.symm mem_union.mpr)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (by have := (card_union_le _ _).trans (Nat.add_le_add low lim)
          rw [Nat.add_mul,one_mul]; omega))
  have one (y : V) (hy : y ∈ U) (z : V) (hz : z ∈ U) (a : ¬g y z) (d : ¬g z y) :
      c y z ∈ D y := by
    obtain ⟨sz,xz,col⟩ := mem_nbr.mp hz
    have yz : y ≠ z := fun e => a (.inl e)
    have no : c x y ≠ o := fun e => out (e ▸ (mem_nbr.mp hy).2.2)
    rcases P.hit x hx y (hU hy) z sz xz yz no with e|e|e
    · exact (d (.inr (.inr (mem_nbr.mpr ⟨hU hy,yz.symm,
        mem_singleton.mpr ((H.sym z y).trans e.symm)⟩)))).elim
    · exact (a (.inr (.inl (mem_nbr.mpr ⟨sz,xz,mem_inter.mpr ⟨e,col⟩⟩)))).elim
    · exact e
  have step (y : V) (hy : y ∈ U) :
      U.card ≤ count U (f y) + (count U (g y) + count U (fun z => g z y)) := by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    by_cases a : g y z
    · exact mem_union_right _ (mem_union_left _ (mem_sel.mpr ⟨hz,a⟩))
    by_cases d : g z y
    · exact mem_union_right _ (mem_union_right _ (mem_sel.mpr ⟨hz,d⟩))
    exact mem_union_left _ (mem_sel.mpr ⟨hz,fun e => a (.inl e),mem_univ _,
      one y hy z hz a d, (H.sym y z).symm ▸ one z hz y hy d a⟩)
  have ff : (∑ y ∈ U, count U (f y)) ≤ 3*U.card*q*b :=
    both hU D (fun i _ => H.all i) short (by rw [← sq]; exact H.sq)
  have gg := times U _ gc
  have u := below U _ step
  rw [sum_add_distrib,sum_add_distrib,← swap_count U U g] at u
  change U.card ≤ _
  by_cases hu : U.card = 0
  · simp [hu]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hu)
  linarith only [u,ff,gg,Nat.mul_le_mul_left U.card H.pos]
variable {r : V → C} {a : ℕ}
lemma bright_size (sym : ∀ x y, c x y = c y x) (P : Cover c S o q) (sub : T ⊆ S)
    (lim : Limited c S o b) (a : ℕ) : T.card ≤ (Bright c T a).card + (2+(2*q+1)*(10*a)+b) := by
  have h : T \ Bright c T a ⊆ T := sdiff_subset
  have e := few_light sym P (h.trans sub) lim (s := 10*a) (by
    intro x hx i
    apply le_trans (card_le_card (filter_subset_filter _ h))
    exact le_of_not_gt (fun u => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨h hx,i,u⟩)))
  have := card_le_card_sdiff_add_card (s := T) (t := Bright c T a)
  omega

noncomputable def lists (P : Cover c S o q) (T : Finset V) (a : ℕ) (x : V) :=
  popular T (P.L x) a

lemma short_lists (P : Cover c S o q) (sub : T ⊆ S) (hx : x ∈ S) (hT : T.card ≤ m*a)
    (pa : 0 < a) : (lists P T a x).card ≤ m*q := by
  have e := pop_bound T (P.L x) a (fun y hy => P.size x hx y (sub hy))
  unfold lists
  apply Nat.le_of_mul_le_mul_right _ pa
  linarith only [e,Nat.mul_le_mul_right q hT,Nat.zero_le (popular T (P.L x) a).card]

/-- Tips outside a column list can only be supported by a few star colours
on each spine. The column vertex may be outside T. -/
lemma unlisted (H : Caps c S B b A) (P : Cover c S o q)
    (sub : T ⊆ S) (sw : W ⊆ S) (hx : x ∈ S)
    (large : ∀ v ∈ W, Star c T a v (r v))
    (pa : 0 < a) (ha : A ≤ a*s)
    (lim : Limited c S o a) (rare : ∀ v ∈ W, x ≠ v ∧ c x v ≠ r v ∧ c x v ∉ lists P T a x) :
    W.card*(6*a) ≤ T.card*(q*s) := by
  have step (v : V) (hv : v ∈ W) : 6*a ≤ count T (fun z => r v ∈ P.L x z) := by
    obtain ⟨vx,ne,no⟩ := rare v hv
    have few : count T (fun z => c x v ∈ P.L x z) ≤ a :=
      le_of_not_gt (mt mem_pop.mpr no)
    let U := nbr c T {r v} v
    have h : U ⊆ (insert x (nbr c S {o} x)) ∪ (sel T (fun z => c x v ∈ P.L x z) ∪
        sel T (fun z => r v ∈ P.L x z)) := by
      intro z hz
      obtain ⟨tz,vz,eq⟩ := mem_nbr.mp hz
      have e := (H.sym z v).trans (mem_singleton.mp eq)
      by_cases d : x = z
      · exact mem_union_left _ (mem_insert.mpr (.inl d.symm))
      by_cases j : c x z = o
      · exact mem_union_left _ (mem_insert_of_mem (mem_nbr.mpr ⟨sub tz,d,mem_singleton.mpr j⟩))
      apply mem_union_right
      have g := P.hit x hx z (sub tz) v (sw hv) vx vz.symm j
      rw [e] at g
      exact (mem_union.mpr
        ((g.resolve_left ne).imp (fun u => mem_sel.mpr ⟨tz,u⟩) (fun u => mem_sel.mpr ⟨tz,u⟩)))
    have h' : U.card ≤ count T (fun z => c x v ∈ P.L x z) +
        count T (fun z => r v ∈ P.L x z) + (a+1) := by
      rw [add_comm _ (a+1)]
      exact (card_le_card h).trans ((card_union_le _ _).trans
        (Nat.add_le_add ((card_insert_le _ _).trans (Nat.add_le_add_right (lim x hx) _))
          (card_union_le _ _)))
    have big : 10*a < U.card := large v hv
    omega
  apply le_trans (below W _ step)
  rw [swap_count W T (fun v z => r v ∈ P.L x z)]
  apply times
  intro z hz
  apply le_trans _ (Nat.mul_le_mul_right s (P.size x hx z (sub hz)))
  apply by_label W (P.L x z) _ r _ (fun _ _ u => u)
  intro i _
  exact (smaller (fun _ _ u => u.2)).trans (star_fiber H sub sw large pa ha i)

end Rainbow.Book
