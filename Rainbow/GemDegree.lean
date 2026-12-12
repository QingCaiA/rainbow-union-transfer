import Rainbow.Relaxed

/-! General estimates with an extra list indexed by the tip. -/
set_option linter.unusedSectionVars false
open Finset
namespace Rainbow.Gem
open Rainbow.Book
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S T W X Y : Finset V} {B : Finset C} {b A q m n s t : ℕ} {x y v w z : V}

open scoped Classical
variable {o : C}

lemma few_light (sym : ∀ x y, c x y = c y x) (P : Relaxed c S o q b) (sub : T ⊆ S) (lim : Limited c S o b)
    (light : ∀ x ∈ T, ∀ i, (nbr c T {i} x).card ≤ s) :
    T.card ≤ 3+(2*q+3)*s + 2*b := by
  rcases T.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨x,hx⟩ := ne
  let E (y z : V) := x = y ∨ y ∈ nbr c T (P.J x z) x
  have es (z : V) (hz : z ∈ T) : count T (fun y => E y z) ≤ 2*s+1 := by
    have sub' : sel T (fun y => E y z) ⊆ insert x (nbr c T (P.J x z) x) :=
      fun _ h => mem_insert.mpr ((mem_sel.mp h).2.imp_left Eq.symm)
    exact (card_le_card sub').trans ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((row_palette fun i _ => light x hx i).trans
        (Nat.mul_le_mul_right _ (P.shortJ x (sub hx) z (sub hz)))) _))
  let extra := fun y => if y ∈ nbr c S {o} x then T.card else 0
  have step (y : V) (hy : y ∈ T) :
      T.card ≤ 2+2*q*s + count T (fun z => y ≠ z ∧ c x z = c y z) + count T (E y)
        + b + extra y := by
    by_cases e : c x y = o ∧ x ≠ y
    · have h : y ∈ nbr c S {o} x := mem_nbr.mpr ⟨sub hy,e.2,mem_singleton.mpr e.1⟩
      unfold extra
      rw [if_pos h]
      omega
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans (card_le_card_sdiff_add_card (s := T) (t := P.Z x y))
    apply Nat.add_le_add _ (P.few x (sub hx) y (sub hy))
    rw [add_assoc]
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
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    obtain ⟨hz,bad⟩ := mem_sdiff.mp hz
    simp only [mem_union,mem_sel]
    have goal : z ∈ ({x,y} : Finset V) ∪ (nbr c T F x ∪ nbr c T F y) ∨ (y ≠ z ∧ c x z = c y z) ∨ E y z := by
      by_cases xz : x = z
      · exact .inl (by simp [xz])
      by_cases yz : y = z
      · exact .inl (by simp [yz])
      by_cases eq : x = y
      · exact .inr (.inl ⟨yz,by rw [eq]⟩)
      rcases P.hit x (sub hx) y (sub hy) z (sub hz) xz yz (fun h => e ⟨h,eq⟩)
        (lim z (sub hz)) bad with e|e|e|e
      · exact .inr (.inl ⟨yz,e⟩)
      · exact .inl (mem_union_right _ (mem_union_left _ (mem_nbr.mpr ⟨hz,xz,e⟩)))
      · exact .inl (mem_union_right _ (mem_union_right _ (mem_nbr.mpr ⟨hz,yz,e⟩)))
      · right; right
        by_cases a' : x = y
        · exact .inl a'
        exact .inr (mem_nbr.mpr ⟨hy,a',e.1⟩)
    simpa only [mem_union,hz,true_and] using goal
  have u := below T _ step
  have ee : (∑ y ∈ T, extra y) ≤ b*T.card := by
    unfold extra
    rw [sum_ite_mem,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (lim x (sub hx)))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,count_same sym,swap_count T T E] at u
  have t' := times T s fun z hz => light z hz (c x z)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show T.Nonempty from ⟨x,hx⟩))
  linarith only [u,t',ee,times T _ es]

/-- Lists at both ends of an edge cost little in aggregate. -/
theorem small_row [Fintype C] (H : Caps c S B b A) (P : Relaxed c S o q b) (out : o ∉ B) (limO : Limited c S o b) (hx : x ∈ S) :
    (nbr c S B x).card ≤ (5*q+16)*b := by
  let U := nbr c S B x
  have hU : U ⊆ S := filter_subset _ _
  let D (y : V) := P.L x y ∪ P.J x y
  have short (y : V) (hy : y ∈ U) : (D y).card ≤ q+2 :=
    (card_union_le _ _).trans (Nat.add_le_add (P.size x hx y (hU hy)) (P.shortJ x hx y (hU hy)))
  let f (y z : V) := y ≠ z ∧ c y z ∈ (univ : Finset C) ∧ c y z ∈ D y ∧ c y z ∈ D z
  let g (y z : V) := z ∈ P.Z x y ∨ y = z ∨ z ∈ nbr c S (D y ∩ B) x ∨ z ∈ nbr c S {c x y} y
  have gc (y : V) (hy : y ∈ U) : count U (g y) ≤ b+((q+2+1)*b+1) := by
    have lim := degree_bound H.sym (hU hy) (H.small _ (mem_nbr.mp hy).2.2)
    have low : (nbr c S (D y ∩ B) x).card ≤ (q+2)*b :=
      (row_palette fun i hi => degree_bound H.sym hx (H.small _ (mem_inter.mp hi).2)).trans
        (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans (short y hy)))
    have sub : sel U (g y) ⊆ P.Z x y ∪ insert y (nbr c S (D y ∩ B) x ∪ nbr c S {c x y} y) := by
      intro z hz
      obtain ⟨_,h⟩ := mem_sel.mp hz
      exact mem_union.mpr (h.imp_right fun u => mem_insert.mpr (u.imp Eq.symm mem_union.mpr))
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (P.few x hx y (hU hy))
    exact (card_insert_le _ _).trans
      (by have := (card_union_le _ _).trans (Nat.add_le_add low lim)
          rw [Nat.add_mul,one_mul]; omega)
  have one (y : V) (hy : y ∈ U) (z : V) (hz : z ∈ U) (a : ¬g y z) (d : ¬g z y) :
      c y z ∈ D y := by
    obtain ⟨sz,xz,col⟩ := mem_nbr.mp hz
    have yz : y ≠ z := fun e => a (.inr (.inl e))
    have no : c x y ≠ o := fun e => out (e ▸ (mem_nbr.mp hy).2.2)
    have bad := a
    replace a := fun u => a (.inr u)
    replace d := fun u => d (.inr u)
    rcases P.hit x hx y (hU hy) z sz xz yz no (limO z sz) (fun h => bad (.inl h)) with e|e|e|e
    · exact (d (.inr (.inr (mem_nbr.mpr ⟨hU hy,yz.symm,
        mem_singleton.mpr ((H.sym z y).trans e.symm)⟩)))).elim
    · exact (a (.inr (.inl (mem_nbr.mpr ⟨sz,xz,mem_inter.mpr ⟨mem_union_left _ e,col⟩⟩)))).elim
    · exact mem_union_left _ e
    · obtain ⟨sy,xy,cl⟩ := mem_nbr.mp hy
      exact (d (.inr (.inl (mem_nbr.mpr ⟨sy,xy,mem_inter.mpr
        ⟨mem_union_right _ e.1,cl⟩⟩)))).elim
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
    exact mem_union_left _ (mem_sel.mpr ⟨hz,fun e => a (.inr (.inl e)),mem_univ _,
      one y hy z hz a d, (H.sym y z).symm ▸ one z hz y hy d a⟩)
  have ff : (∑ y ∈ U, count U (f y)) ≤ 3*U.card*(q+2)*b :=
    both hU D (fun i _ => H.all i) short (by rw [← sq]; exact H.sq)
  have gg := times U _ gc
  have u := below U _ step
  rw [sum_add_distrib,sum_add_distrib,← swap_count U U g] at u
  change U.card ≤ _
  by_cases hu : U.card = 0
  · simp [hu]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hu)
  linarith only [u,ff,gg,Nat.mul_le_mul_left U.card H.pos]
lemma bright_size (sym : ∀ x y, c x y = c y x) (P : Relaxed c S o q b) (sub : T ⊆ S) (lim : Limited c S o b)
    (a : ℕ) : T.card ≤ (Bright c T a).card + (3+(2*q+3)*(10*a)+2*b) := by
  have h : T \ Bright c T a ⊆ T := sdiff_subset
  have e := few_light sym P (h.trans sub) lim (s := 10*a) (by
    intro x hx i
    apply le_trans (card_le_card (filter_subset_filter _ h))
    exact le_of_not_gt (fun u => (mem_sdiff.mp hx).2 (mem_sel.mpr ⟨h hx,i,u⟩)))
  have := card_le_card_sdiff_add_card (s := T) (t := Bright c T a)
  omega

end Rainbow.Gem
