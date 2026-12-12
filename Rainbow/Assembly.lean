import Rainbow.Ledger
import Rainbow.Reserve
import Rainbow.ExtendThin

/-! The threshold construction. A preliminary allocation with a single
primary colour certifies the total cost before any actual choices are made. -/
open Finset
namespace Rainbow.Gem
open Rainbow.Book Rainbow.Cuts
open scoped Classical
set_option linter.unusedSectionVars false
variable {k t h K : ℕ} {X Y I : Type*}
variable [Fintype X] [Fintype Y] [Fintype I] [LinearOrder X] [LinearOrder Y] [LinearOrder I]

lemma exact_bill (g : Y → I) (D : X → ℕ) (w : Money k)
    (total : (∑ i, w i) = edges (Fintype.card (X ⊕ Y)))
    (target : Money k) (d : Y → Fin k) (R : X → Y → Prop)
    (deg : ∀ x, count univ (R x) = D x)
    (charge : ∀ j, bill univ (feesY g R) d j = target j) :
    (∑ i, w i) = (∑ i, outside g i) + (∑ x, due D (Fintype.card Y) x) + ∑ j, target j := by
  rw [total,ledger g R D deg]
  simp_rw [← charge]
  rw [bill_sum]

lemma thin_split (p : X → Fin k) (q : I → Fin k) (d : Y → Fin k)
    (f : X → I) (g : Y → I) (R : X → Y → Prop) (shape : ∀ x y, R x y → f x = g y) :
    Thin (splitPaint p q d g R) univ := by
  refine thin_paint _ p d f g q (symmetric p q d g R) ?_ ?_ (fun _ _ => rfl) _
  · intro x z
    change p (min x z) = p x ∨ p (min x z) = p z
    exact (min_choice x z).imp (congrArg p) (congrArg p)
  intro x y
  by_cases h : R x y
  · right; exact ⟨shape _ _ h,by simp [splitPaint,h]⟩
  left; simp [splitPaint,h]

abbrev Host (t h K k : ℕ) := Left t h K k ⊕ Right t h k

lemma sizes (htk : t*h = K) :
    Fintype.card (Right t h k) = 2*K+k ∧
    Fintype.card (Left t h K k) = t*K + (h*(2*h)+k*t) := by
  simp [Right,Left,Columns,Points,← mul_assoc,htk,mul_comm K 2]

set_option maxHeartbeats 1400000 in
theorem base_case [LinearOrder (Left t h K k)] [LinearOrder (Right t h k)]
    [LinearOrder (GroupId t h k)] (hk : 1 ≤ k) (ht : 64 ≤ t) (ht2 : h = t*t)
    (htk : t*h = K) (big : 64*k ≤ K) (w : Money k)
    (hw : (∑ j,w j) = edges (Fintype.card (Host t h K k))) :
    Done (V := Host t h K k) univ w := by
  have th : t ≤ h := by rw [ht2]; exact Nat.le_mul_of_pos_right _ (by omega)
  have fat : 64*h ≤ K := htk ▸ Nat.mul_le_mul_right h ht
  have small : k ≤ t*h := by omega
  have pos : 1 ≤ t := by omega
  let g := v w pos small
  have lim (y : Right t h k) : inside g y ≤ 2*h :=
    (Nat.le_succ _).trans ((inside_cap g y).trans (v_bound w pos small th _))
  have little (i : Fin k) : inside g (.inr i) ≤ tiny w (2*h) i :=
    Nat.le_of_succ_le_succ ((inside_cap g (.inr i)).trans (v_small w pos small i))
  obtain ⟨D,cap,pick⟩ := slots w hk pos th htk big fat (inside g) lim little
  let M := K*K + ∑ y : Columns t h, inside g (.inl y)
  have large : K*K ≤ M := Nat.le_add_right _ _
  have hM : 2*h ≤ M := (le_trans (by omega : 2*h ≤ K)
    (Nat.le_mul_of_pos_right K (by omega))).trans large
  let i : Fin k := ⟨0,hk⟩
  let stub : Money k := fun j => if j = i then M else 0
  have stub_sum : (∑ j, stub j) = M := by simp [stub]
  have stub_low (j : Fin k) : stub j = 0 ∨ 2*h ≤ stub j := by
    unfold stub; split <;> omega
  let m := due D (Fintype.card (Right t h k))
  have tot : (∑ j, w j) = (∑ i, outside g i) + (∑ x, m x) + M + ∑ j, tiny w (2*h) j := by
    obtain ⟨d,R,_,hd,bal⟩ := pick stub stub_low stub_sum
    have eq := exact_bill g D w hw (fun j => stub j + tiny w (2*h) j) d R hd bal
    rw [sum_add_distrib,stub_sum,← add_assoc] at eq
    exact eq
  obtain ⟨sizeY,sizeX⟩ := sizes (k := k) htk
  have le : t*K ≤ Fintype.card (Left t h K k) := by omega
  have room : h*K*K ≤ Fintype.card (Left t h K k)*Fintype.card (Left t h K k) := by
    apply le_trans _ (Nat.mul_le_mul le le)
    rw [ht2]; exact le_of_eq (by ring)
  have nx : 2*K ≤ Fintype.card (Left t h K k) :=
    (Nat.mul_le_mul_right K (by omega : 2 ≤ t)).trans le
  have bound (i : GroupId t h k) : outside g i ≤ 12*h*K := by
    apply le_trans (outside_cap _ _)
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (v_bound w pos small th i))
      (show Fintype.card (Right t h k) ≤ 3*K by omega))
    exact le_of_eq (by ring)
  have lo (x) : price (fun x : Left t h K k => x) x + K ≤ m x := by
    have := cap x; unfold m due; omega
  have hi (x) : m x ≤ price (fun x : Left t h K k => x) x + 3*K := by
    unfold m due; omega
  obtain ⟨p,q,w',low',sum',bal'⟩ :=
    reserve hk big fat room nx w (outside g) bound m lo hi tot large
  obtain ⟨d,R,shape,deg,charge⟩ := pick w' low' sum'
  refine ⟨splitPaint p q d g R,symmetric _ _ _ _ _,?_,thin_split p q d u g R shape⟩
  intro j
  have e := split_mass p q d g R D deg j
  have eq : bill univ (feesY g R) d j = w' j + tiny w (2*h) j := charge j
  rw [eq,← bal' j] at e
  convert e using 1
  unfold mass pairs
  congr 1
  ext e
  simp
end Rainbow.Gem
