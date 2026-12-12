import Rainbow.Payments
open Finset
namespace Rainbow.Book
open Cuts
variable {k n t h K : ℕ} {X Y I : Type*}
set_option linter.unusedSectionVars false

variable [Fintype X] [Fintype Y] [LinearOrder X] [LinearOrder Y] [LinearOrder I] [Fintype I]

theorem paint_mass (p : X → Fin k) (v : Y → I) (q : I → Fin k)
    (f : X → Y → Fin k) (j : Fin k) :
    mass (paint p v q f) univ {j} =
    2*bill univ (price (fun x : X => x)) p j + 2*bill univ (price v) q j +
      2*(∑ x, ∑ y, if f x y = j then 1 else 0) := by
  rw [mass_eq]
  simp only [Fintype.sum_sum_type,sum_add_distrib]
  have a (x : X) (z : X) :
      hits j (paint p v q f) (.inl x) (.inl z) = hits j (fun x z => p (min x z)) x z := by
    simp [hits,paint]
  have b (y : Y) (z : Y) :
      hits j (paint p v q f) (.inr y) (.inr z) = hits j (fun y z => q (min (v y) (v z))) y z := by
    simp [hits,paint]
  have l' (x : X) (y : Y) :
      hits j (paint p v q f) (.inl x) (.inr y) = if f x y = j then 1 else 0 := by
    simp [hits,paint]
  have r' (y : Y) (x : X) :
      hits j (paint p v q f) (.inr y) (.inl x) = if f x y = j then 1 else 0 := by
    simp [hits,paint]
  simp_rw [a,b,l',r']
  rw [internal (fun x : X => x) p j,internal v q j,
    sum_comm (s := (univ : Finset Y)) (t := (univ : Finset X))]
  omega

abbrev Rows (t h : ℕ) := Fin t × Fin h
abbrev Columns (t h : ℕ) := Fin t × Fin h × Bool
abbrev Points (t K : ℕ) := Fin t × Fin K

/-- Use exactly one of two slots in each matched block. -/
noncomputable def pairFill (p : Points t K → Fin k)
    (f : Rows t h → Fin K → Fin k) (l' : Rows t h → Fin k)
    (x : Points t K) (y : Columns t h) :=
  if x.1 = y.1 ∧ ((f (y.1,y.2.1) x.2 = l' (y.1,y.2.1)) ↔ y.2.2 = true) then
    f (y.1,y.2.1) x.2 else p x

theorem paired (hk : 1 ≤ k) (big : 64*k ≤ K) (htk : t*h = K)
    (p : Points t K → Fin k) (w : Money k) (hw : (∑ j, w j) = K*K) :
    ∃ (d : Columns t h → Fin k) (g : Points t K → Columns t h → Fin k),
      Format Prod.fst Prod.fst p d g ∧
      ∀ j, (∑ x, ∑ y, if g x y = j then 1 else 0) + (∑ x, if p x = j then h else 0) =
        w j + ∑ x, if p x = j then 2*K else 0 := by
  have cr : (univ : Finset (Rows t h)).card = K := by simp [Rows,htk]
  have cc : (univ : Finset (Fin K)).card = K := by simp
  obtain ⟨f,hf,shape⟩ := Rectangle.fill hk (A := (univ : Finset (Rows t h)))
    (B := (univ : Finset (Fin K))) (w := w) (by rw [cc]; omega) (by rw [cr,cc,hw])
    (by rw [cr]; exact (card_le_card (subset_univ _)).trans (by simp; omega))
  have e (y : Rows t h) := shape y (mem_univ _)
  choose l' r' hr using e
  let d (y : Columns t h) := if y.2.2 then l' (y.1,y.2.1) else r' (y.1,y.2.1)
  let g := pairFill p f l'
  refine ⟨d,g,?_,?_⟩
  · rintro x ⟨i,z,_|_⟩
    · by_cases a : x.1 = i
      · by_cases b : f (i,z) x.2 = l' (i,z)
        · simp [g,pairFill,a,b]
        · have eq := (hr (i,z) x.2 (mem_univ _)).resolve_left b
          right; exact ⟨a,by simp [g,pairFill,d,a,b]; exact eq⟩
      · simp [g,pairFill,a]
    · by_cases a : x.1 = i
      · by_cases b : f (i,z) x.2 = l' (i,z)
        · right; exact ⟨a,by simp [g,pairFill,d,a,b]⟩
        · simp [g,pairFill,a,b]
      · simp [g,pairFill,a]
  intro j
  let P (x : Points t K) (y : Columns t h) := if g x y = j then 1 else 0
  let D (x : Points t K) := if p x = j then 1 else 0
  let Q (x : Points t K) (i : Fin t) (z : Fin h) :=
    if x.1 = i then (if f (i,z) x.2 = j then 1 else 0) else 0
  have each (x : Points t K) (i : Fin t) (z : Fin h) :
      (∑ b, P x (i,z,b)) + (if x.1 = i then D x else 0) =
        Q x i z + (D x + D x) := by
    rw [Fintype.sum_bool]
    by_cases a : x.1 = i <;> by_cases b : f (i,z) x.2 = l' (i,z) <;>
      simp [P,Q,D,g,pairFill,a,b] <;> omega
  have row (x : Points t K) :
      (∑ y, P x y) + (if p x = j then h else 0) =
        (∑ i, ∑ z, Q x i z) + (if p x = j then 2*K else 0) := by
    have u := sum_congr (s₁ := (univ : Finset (Fin t))) (s₂ := univ) rfl
      (fun i _ => sum_congr (s₁ := (univ : Finset (Fin h))) (s₂ := univ) rfl
        (fun z _ => each x i z))
    simp only [sum_add_distrib] at u
    have a : (∑ i : Fin t, ∑ _ : Fin h, if x.1 = i then D x else 0) =
        if p x = j then h else 0 := by
      rw [sum_comm]
      simp [D]
    have b : ((∑ _i : Fin t, ∑ _ : Fin h, D x) + (∑ _i : Fin t, ∑ _ : Fin h, D x)) =
        if p x = j then 2*K else 0 := by
      by_cases eq : p x = j
      · simp [D,eq,htk]; omega
      · simp [D,eq]
    rw [a,b] at u
    simpa only [Columns,Fintype.sum_prod_type] using u
  have allQ : (∑ x, ∑ i, ∑ z, Q x i z) = w j := by
    rw [← hf j]
    have single (x : Points t K) : (∑ i, ∑ z, Q x i z) =
        ∑ z : Fin h, if f (x.1,z) x.2 = j then 1 else 0 := by
      rw [sum_comm]
      simp only [Q,Fintype.sum_ite_eq]
    simp_rw [single]
    simp only [Points,Rows,Fintype.sum_prod_type,card_filter]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have u := sum_congr (s₁ := (univ : Finset (Points t K))) (s₂ := univ) rfl (fun x _ => row x)
  rw [sum_add_distrib,sum_add_distrib,allQ] at u
  exact u
end Rainbow.Book
