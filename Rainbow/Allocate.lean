import Rainbow.Rectangle

/-! Splitting a row of variable cost between two labels while paying the
two fixed endpoint costs. -/

open Finset
namespace Rainbow.Gem
open Cuts Rectangle

variable {I : Type*} [DecidableEq I] {U : Finset I} {a b : I → ℕ}
  {k K H : ℕ} {w : Money k} {i j : Fin k} {y : I}

/-- When the selected label is removed, either every other label has
enough for two widths or the remaining average can absorb a two-width loss. -/
private def Reserve (K : ℕ) (w : Money k) (i : Fin k) :=
  (∀ j ∈ (live w).erase i, 2*K ≤ w j) ∨
  ((live w).erase i).card*(4*K) + 2*K + w i ≤ ∑ j, w j

private def Safe (K : ℕ) (w : Money k) :=
  (live w).card ≤ 1 ∨ ∃ i ∈ live w, Reserve K w i

private lemma safe_of_total (h : (live w).card*(4*K) ≤ ∑ j, w j) : Safe K w := by
  by_cases p : ∃ i ∈ live w, w i < 2*K
  · obtain ⟨i,hi,low⟩ := p
    refine .inr ⟨i,hi,.inr ?_⟩
    rw [← card_erase_add_one hi, Nat.succ_mul] at h
    omega
  push_neg at p
  rcases (live w).eq_empty_or_nonempty with z | ⟨i,hi⟩
  · exact .inl (by simp [z])
  exact .inr ⟨i,hi,.inl fun j hj => p j (mem_erase.mp hj).2⟩

private lemma partner (pk : 0 < K) (two : 1 < (live w).card)
    (hi : i ∈ live w) (res : Reserve K w i) :
    ∃ j ∈ (live w).erase i, 2*K ≤ w j := by
  rcases res with h|h
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((live w).erase i).card by
      have := card_erase_add_one hi; omega)
    exact ⟨j,hj,h j hj⟩
  by_contra! bad
  have cap : ∑ j ∈ (live w).erase i, w j ≤ ((live w).erase i).card*(4*K) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => by have := bad j hj; omega
  have e := sum_erase_add (live w) w hi
  rw [total_live] at e
  omega

private lemma after_full (hi : i ∈ live w) (res : Reserve K w i)
    {t : ℕ} (pay : t < w i) : Safe K (spend w i t) := by
  have same : live (spend w i t) = live w := by
    ext j
    by_cases e : j = i
    · subst j
      simp [hi,mem_live,spend,pay,show 0 < w i by omega]
    simp [mem_live,spend,e]
  right
  refine ⟨i,by rw [same]; exact hi,?_⟩
  unfold Reserve
  rw [same]
  rcases res with h|h
  · left
    intro j hj
    simpa [spend,(mem_erase.mp hj).1] using h j hj
  right
  have := spent pay.le
  simp only [spend, if_true] at *
  omega

private lemma finish_label (pk : 0 < K) (big : 32*H ≤ K)
    (low : ∀ z, w z = 0 ∨ H ≤ w z)
    (res : Reserve K w i) (hj : j ∈ (live w).erase i) (ample : 2*K ≤ w j)
    {t : ℕ} (cost : t ≤ K+6*H) :
    ∃ v : Money k, Safe K v ∧ (∀ z, v z = 0 ∨ H ≤ v z) ∧
      (∑ z, v z) + w i + t = ∑ z, w z ∧
      ∀ z, w z = v z + (if i = z then w i else 0) + (if j = z then t else 0) := by
  let v := spend (spend w i (w i)) j t
  have ne := (mem_erase.mp hj).1
  have vi : v i = 0 := by simp [v,spend,ne.symm]
  have vj : v j = w j - t := by simp [v,spend,ne]
  have unchanged (z : Fin k) (p : z ≠ i) (q : z ≠ j) : v z = w z := by
    simp [v,spend,p,q]
  have live' : live v = (live w).erase i := by
    ext z
    by_cases p : z = i
    · subst z; simp [mem_live,vi]
    by_cases q : z = j
    · subst z; simp [mem_live,ne,vj]; omega
    simp [mem_live,p,unchanged _ p q]
  have pay : t ≤ spend w i (w i) j := by simp [spend,ne]; omega
  have eq : (∑ z, v z) + w i + t = ∑ z, w z := by
    have a' := spent (e := w) (i := i) (d := w i) le_rfl
    have b' := spent pay
    unfold v
    omega
  refine ⟨v,?_,?_,eq,?_⟩
  · rcases res with h|h
    · refine .inr ⟨j,by rw [live']; exact hj,.inl ?_⟩
      intro z hz
      obtain ⟨q,g⟩ := mem_erase.mp hz
      rw [live'] at g
      rw [unchanged _ (mem_erase.mp g).1 q]
      exact h z g
    apply safe_of_total
    rw [live']
    omega
  · intro z
    by_cases p : z = i
    · exact .inl (p.symm ▸ vi)
    by_cases q : z = j
    · subst z; right; omega
    rw [unchanged _ p q]
    exact low z
  · intro z
    have x := refund (e := w) (i := i) (d := w i) le_rfl z
    have u := refund pay z
    simp only [eq_comm (a := i) (b := z), eq_comm (a := j) (b := z)]
    unfold v
    omega

private def Filled (U : Finset I) (a b : I → ℕ) (K : ℕ) (w : Money k) :=
  ∃ (l r : I → Fin k) (d : I → ℕ), (∀ y ∈ U, d y ≤ K) ∧
    ∀ j, w j = ∑ y ∈ U, ((if l y = j then a y+d y else 0) +
      (if r y = j then b y+(K-d y) else 0))

private lemma add_row (hy : y ∈ U) (i j : Fin k) {v : Money k} {s t : ℕ}
    (lo : a y ≤ s) (up : s ≤ a y + K) (tot : s + t = K + a y + b y)
    (eq : ∀ z, w z = v z + (if i = z then s else 0) + (if j = z then t else 0))
    (f : Filled (U.erase y) a b K v) : Filled U a b K w := by
  obtain ⟨l,r,d,bound,pay⟩ := f
  refine ⟨Function.update l y i,Function.update r y j,Function.update d y (s-a y),?_,?_⟩
  · intro u hu
    by_cases p : u = y
    · subst u; simp; omega
    simpa [p] using bound u (mem_erase.mpr ⟨p,hu⟩)
  intro z
  rw [← sum_erase_add _ _ hy]
  have sub (u : I) (h : u ∈ U.erase y) := (mem_erase.mp h).1
  have keep : (∑ u ∈ U.erase y, ((if Function.update l y i u = z then
      a u+Function.update d y (s-a y) u else 0) +
      (if Function.update r y j u = z then b u+(K-Function.update d y (s-a y) u) else 0))) =
      v z := by
    rw [pay]
    apply sum_congr rfl
    intro u hu
    simp [sub u hu]
  rw [keep]
  simp only [Function.update_self,show a y + (s-a y) = s by omega,
    show b y + (K-(s-a y)) = t by omega,← add_assoc,eq z]

omit [DecidableEq I] in
private lemma single_label (hk : 1 ≤ k) (one : (live w).card ≤ 1)
    (total : (∑ j, w j) = ∑ y ∈ U, (K+a y+b y)) : Filled U a b K w := by
  obtain ⟨i,only⟩ : ∃ i, ∀ j ∈ live w, j = i := by
    rcases (live w).eq_empty_or_nonempty with e|⟨i,hi⟩
    · exact ⟨⟨0,hk⟩,by simp [e]⟩
    exact ⟨i,fun _ hj => card_le_one.mp one _ hj _ hi⟩
  have zero (j : Fin k) (ne : j ≠ i) : w j = 0 :=
    Nat.eq_zero_of_not_pos (fun h => ne (only j (mem_live.mpr h)))
  refine ⟨fun _ => i,fun _ => i,fun _ => K,fun _ _ => le_rfl,?_⟩
  intro z
  by_cases e : i = z
  · subst z
    rw [sum_eq_single i (fun j _ ne => zero j ne) (by simp)] at total
    simpa [add_comm K] using total
  simp [e,zero z (Ne.symm e)]

private lemma add_two_rows {v : Money k} {z : I} (hy : y ∈ U) (hz : z ∈ U.erase y)
    (i j : Fin k) {s t p q : ℕ}
    (lo : a y ≤ s) (up : s ≤ a y + K) (tot : s + t = K + a y + b y)
    (lo' : a z ≤ p) (up' : p ≤ a z + K) (tot' : p + q = K + a z + b z)
    (eq : ∀ x, w x = v x + (if i = x then s+p else 0) + (if j = x then t+q else 0))
    (f : Filled ((U.erase y).erase z) a b K v) : Filled U a b K w := by
  let u := fun x => v x + (if i = x then p else 0) + (if j = x then q else 0)
  exact add_row hy i j lo up tot (v := u) (fun x => by
    rw [eq]; dsimp [u]; split_ifs <;> omega) (add_row hz i j lo' up' tot' (fun _ => rfl) f)

private lemma fill_safe (hk : 1 ≤ k) (pk : 0 < K) (big : 32 * H ≤ K)
    (ac : ∀ y ∈ U, a y ≤ H) (bc : ∀ y ∈ U, b y ≤ H)
    (low : ∀ j, w j = 0 ∨ H ≤ w j)
    (total : (∑ j, w j) = ∑ y ∈ U, (K + a y + b y))
    (safe : Safe K w) : Filled U a b K w := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    by_cases one : (live w).card ≤ 1
    · exact single_label hk one total
    obtain ⟨i,hi,res⟩ := safe.resolve_left one
    have pos := mem_live.mp hi
    have il := (low i).resolve_left pos.ne'
    obtain ⟨j,hj,ample⟩ := partner pk (by omega) hi res
    have jhi : w j ≤ ∑ z, w z := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have ne : U.Nonempty := by
      by_contra e
      rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at total
      omega
    obtain ⟨y,hy⟩ := ne
    have ay := ac y hy
    have by' := bc y hy
    let L := K+a y+b y
    have split : (∑ z, w z) = (∑ z ∈ U.erase y, (K+a z+b z)) + L :=
      total.trans (sum_erase_add _ _ hy).symm
    have step {v : Money k} := ih (w := v) (U.erase y) (erase_ssubset hy)
      (fun z hz => ac z (mem_erase.mp hz).2) (fun z hz => bc z (mem_erase.mp hz).2)
    by_cases full : L + H < w i
    · have pay : L < w i := by omega
      have min' (z : Fin k) : spend w i L z = 0 ∨ H ≤ spend w i L z := by
        by_cases e : z = i
        · subst z; right; simp [spend]; omega
        simpa [spend,e] using low z
      have bal : (∑ z, spend w i L z) = ∑ u ∈ U.erase y, (K+a u+b u) := by
        have := spent pay.le
        omega
      refine add_row hy i i (s := a y) (t := K+b y) le_rfl (by omega) (by omega) ?_
        (step min' bal (after_full hi res pay))
      intro z
      have e := refund pay.le z
      by_cases iz : i = z
      · subst z; simp only [if_true] at *; unfold L at *; omega
      simp [iz,Ne.symm iz] at e ⊢
      exact e.symm
    by_cases small : w i ≤ K
    · let t := L - w i
      obtain ⟨v,safe',low',eq,f⟩ := finish_label pk big low res hj ample
        (t := t) (by unfold t L; omega)
      have both : w i + t = K+a y+b y := by unfold t L; omega
      have bal : (∑ z, v z) = ∑ u ∈ U.erase y, (K+a u+b u) := by
        unfold L at split
        omega
      exact add_row hy i j (by omega) (by omega) both f (step low' bal safe')
    have ex : (U.erase y).Nonempty := by
      by_contra e
      rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at split
      unfold L at split
      omega
    obtain ⟨z,hz⟩ := ex
    have sz := (mem_erase.mp hz).2
    have az := ac z sz
    have bz := bc z sz
    let M := K+a z+b z
    let s := w i / 2
    let p := w i - s
    let t := L - s
    let q := M - p
    have sp : s+p = w i := by unfold p s; omega
    have ls : H ≤ s ∧ s ≤ K := by unfold s; unfold L at full; omega
    have lp : H ≤ p ∧ p ≤ K := by unfold p s; unfold L at full; omega
    have st : s+t = K+a y+b y := by unfold t L; omega
    have pq : p+q = K+a z+b z := by unfold q M; omega
    obtain ⟨v,safe',low',eq,f⟩ := finish_label pk big low res hj ample
      (t := t+q) (by omega)
    have bal : (∑ x, v x) = ∑ u ∈ (U.erase y).erase z, (K+a u+b u) := by
      rw [← sum_erase_add _ _ hz] at split
      unfold L at split
      omega
    have next' := ih ((U.erase y).erase z) (Finset.ssubset_of_subset_of_ssubset
      (erase_subset _ _) (erase_ssubset hy))
      (fun x hx => ac x (mem_erase.mp (mem_erase.mp hx).2).2)
      (fun x hx => bc x (mem_erase.mp (mem_erase.mp hx).2).2) low' bal safe'
    exact add_two_rows hy hz i j (by omega) (by omega) st (by omega) (by omega) pq
      (by rw [sp]; exact f) next'

/-- Each row uses its two designated labels for the fixed endpoint prices
and partitions the remaining width arbitrarily between these same labels. -/
theorem allocate (hk : 1 ≤ k) (pk : 0 < K) (big : 32 * H ≤ K)
    (ac : ∀ y ∈ U, a y ≤ H) (bc : ∀ y ∈ U, b y ≤ H)
    (low : ∀ j, w j = 0 ∨ H ≤ w j)
    (total : (∑ j, w j) = ∑ y ∈ U, (K + a y + b y))
    (wide : 4 * (live w).card ≤ U.card) :
    ∃ (l r : I → Fin k) (d : I → ℕ), (∀ y ∈ U, d y ≤ K) ∧
      ∀ j, w j = ∑ y ∈ U, ((if l y = j then a y+d y else 0) +
        (if r y = j then b y+(K-d y) else 0)) := by
  apply fill_safe hk pk big ac bc low total
  apply safe_of_total
  rw [total, ← mul_assoc, mul_comm _ 4]
  apply (Nat.mul_le_mul_right K wide).trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun y _ => by omega

end Rainbow.Gem
