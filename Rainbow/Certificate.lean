import Rainbow.Safe
import Rainbow.Roots

/-! A finite forcing certificate, closed under bounded forbidden sets. -/
open Finset
namespace Rainbow.Union

/-- false is the triangle window. true additionally imposes the two cubic bounds. -/
structure Window (mid : Bool) (n b A : ℕ) : Prop where
  ba : b ≤ A
  room : n^2 ≤ b^3
  extra : mid = true → n ≤ A ∧ A*n ≤ b^3 ∧ n^3 ≤ b^4

noncomputable def cost (n b A : ℕ) : ℝ := (b:ℝ)^2 + A*(1+Real.log n)

/-- One specified colour is unavailable. It may mark any set of missing pairs. -/
def Cert {W : Type*} (mid : Bool) (X : Finset W) (G : W → W → Prop) (r : ℕ) : Prop :=
  ∀ {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C]
    {c : V → V → C} {S : Finset V} {B : Finset C} {b A : ℕ},
    Caps c S B b A → Window mid S.card b A → ∀ o : C, o ∉ B →
    (r:ℝ)*cost S.card b A < mass c S B → Safe c S {o} X G

def Robust {W : Type*} (mid : Bool) (X : Finset W) (G : W → W → Prop) :=
  ∃ r, Cert mid X G r

variable {V C : Type} {W : Type*} {X : Finset W} {G : W → W → Prop}
    {S T : Finset V} {b A r s n m : ℕ} {mid : Bool}

lemma log_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  by_cases h : n = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h))

lemma cost_base (n b A : ℕ) : (b:ℝ)^2 ≤ cost n b A :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by have := log_nonneg n; linarith))

lemma cost_nonneg (n b A : ℕ) : 0 ≤ cost n b A :=
  (sq_nonneg _).trans (cost_base n b A)

lemma cost_sub (sub : T ⊆ S) (b A : ℕ) : cost T.card b A ≤ cost S.card b A :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (logCard_mono sub))
    (Nat.cast_nonneg _))

lemma Window.sub (p : Window mid n b A) (h : m ≤ n) : Window mid m b A := by
  refine ⟨p.ba,(Nat.pow_le_pow_left h _).trans p.room,fun e => ?_⟩
  obtain ⟨u,v,w⟩ := p.extra e
  exact ⟨h.trans u,(Nat.mul_le_mul_left _ h).trans v,(Nat.pow_le_pow_left h _).trans w⟩

lemma Window.size (p : Window mid n b A) (pos : 1 ≤ b) : n ≤ b^2 := by
  have h : n^2 ≤ (b^2)^2 :=
    p.room.trans (by rw [← pow_mul];exact Nat.pow_le_pow_right pos (by decide))
  exact le_of_not_gt fun e => (not_le.mpr (Nat.pow_lt_pow_left e (by decide : (2:ℕ) ≠ 0))) h

lemma Window.stretch (p : Window mid n b A) (hm : 1 ≤ m) : Window mid n (m*b) (m*A) := by
  have hb : b ≤ m*b := Nat.le_mul_of_pos_left _ hm
  refine ⟨Nat.mul_le_mul_left _ p.ba,p.room.trans (Nat.pow_le_pow_left hb _),fun e => ?_⟩
  obtain ⟨u,v,w⟩ := p.extra e
  refine ⟨u.trans (Nat.le_mul_of_pos_left _ hm),?_,w.trans (Nat.pow_le_pow_left hb _)⟩
  rw [mul_assoc,mul_pow]
  exact (Nat.mul_le_mul_left _ v).trans
    (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hm (by decide : 1 ≤ 3)))

lemma cost_stretch (n b A : ℕ) (hm : 1 ≤ m) :
    cost n (m*b) (m*A) ≤ (m:ℝ)^2*cost n b A := by
  unfold cost
  push_cast
  rw [mul_pow,mul_add ((m:ℝ)^2),mul_assoc (m:ℝ)]
  apply add_le_add le_rfl
  have t : (m:ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show m ≤ m^2 by rw [sq];exact Nat.le_mul_of_pos_left _ hm)
  exact mul_le_mul_of_nonneg_right t
    (mul_nonneg (Nat.cast_nonneg _) (by have := log_nonneg n;linarith))

lemma Cert.weaken (p : Cert mid X G r) (h : r ≤ s) : Cert mid X G s := by
  intro V C _ _ _ c S B b A H w o out big
  exact p H w o out (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (cost_nonneg ..)) big)

theorem Robust.middle (p : Robust false X G) : Robust true X G := by
  obtain ⟨r,p⟩ := p
  refine ⟨r,?_⟩
  intro V C _ _ _ c S B b A H w o out big
  exact p H ⟨w.ba,w.room,by simp⟩ o out big

variable [DecidableEq V] [DecidableEq C] {c : V → V → C} {B F : Finset C}

/-- Identify all blocked colours with a single label. -/
noncomputable def mask (c : V → V → C) (F : Finset C) (o : C) (x y : V) := if c x y ∈ F then o else c x y

lemma mask_caps (H : Caps c S B b A) {o : C} (mem : o ∈ F)
    (few : F.card ≤ m) (sub : T ⊆ S) :
    Caps (mask c F o) T (B \ F) (m*b) (m*A) ∧
    mass (mask c F o) T (B \ F) = mass c T (B \ F) := by
  have hm := (card_pos.mpr (show F.Nonempty from ⟨o,mem⟩)).trans_le few
  have one (i) (ne : i ≠ o) : mass (mask c F o) T {i} ≤ mass c S {i} := by
    apply card_le_card
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,d,h⟩ := mem_pairs.mp h
    have a := mem_singleton.mp h
    unfold mask at a
    split at a
    · exact (ne a.symm).elim
    exact mem_pairs.mpr ⟨sub hx,sub hy,d,mem_singleton.mpr a⟩
  refine ⟨⟨fun x y => by simp only [mask,H.sym x y],Nat.mul_pos hm H.pos,?_,?_,?_⟩,?_⟩
  · rw [mul_pow]
    exact Nat.mul_le_mul (by rw [sq];exact Nat.le_mul_of_pos_left _ hm) H.sq
  · intro i
    by_cases e : i = o
    · subst i
      have le : mass (mask c F o) T {o} ≤ mass c S F := by
        apply card_le_card
        rintro ⟨x,y⟩ h
        obtain ⟨a,d,u,h⟩ := mem_pairs.mp h
        refine mem_pairs.mpr ⟨sub a,sub d,u,?_⟩
        have j := mem_singleton.mp h
        unfold mask at j
        split at j
        · assumption
        exact j.symm ▸ mem
      exact le.trans ((mass_bound c S F A (fun i _ => H.all i)).trans
        ((Nat.mul_le_mul_right _ few).trans_eq (by ring)))
    exact (one _ e).trans ((H.all _).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hm)))
  · intro i hi
    have a := mem_sdiff.mp hi
    exact (one i (fun e => a.2 (e.symm ▸ mem))).trans ((H.small _ a.1).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hm)))
  unfold mass
  congr 1
  ext ⟨x,y⟩
  by_cases a : c x y ∈ F <;> simp [mask,a,mem]

noncomputable def allowance (r h : ℕ) := r*(h+1)^2 + 4*(h+1)

/-- Simultaneous arbitrary vertex and colour deletions. -/
theorem Cert.avoid [Fintype C] (p : Cert mid X G r)
    (H : Caps c S B b A) (w : Window mid S.card b A)
    (o : C) (D : Finset V) (F : Finset C) (du : D.card ≤ m) (fu : F.card ≤ m)
    (big : (allowance r m:ℝ)*cost S.card b A < mass c S B) :
    Safe c (S \ D) F X G := by
  let U := insert o F
  let T := S \ D
  have sub : T ⊆ S := sdiff_subset
  have eo : o ∈ U := mem_insert_self ..
  have few : U.card ≤ m+1 := (card_insert_le _ _).trans (Nat.add_le_add_right fu _)
  obtain ⟨cap,eq⟩ := mask_caps H eo few sub
  have loss : mass c S B ≤ mass c T (B \ U) + 4*(m+1)*b^2 := by
    have h := remove_loss H S Subset.rfl D U
    have l : b ≤ b^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ H.pos
    change mass c S B ≤ mass c (S \ D) (B \ U) + _
    linarith only [h,Nat.mul_le_mul (du.trans (Nat.le_succ _)) (w.size H.pos),Nat.mul_le_mul few l]
  have paid : (mass c S B:ℝ) ≤ mass c T (B \ U) + 4*((m:ℝ)+1)*b^2 := by exact_mod_cast loss
  have high : (r:ℝ)*cost T.card ((m+1)*b) ((m+1)*A) < mass (mask c U o) T (B \ U) := by
    rw [eq]
    have le := (cost_stretch T.card b A (by omega : 1 ≤ m+1)).trans
      (mul_le_mul_of_nonneg_left (cost_sub sub b A) (sq_nonneg _))
    unfold allowance at big
    push_cast at big le
    linarith only [paid,big,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left (cost_base S.card b A) (by positivity : (0:ℝ) ≤ (m:ℝ)+1)]
  obtain ⟨f,l,i,a,e⟩ := p cap ((w.sub (card_le_card sub)).stretch (Nat.succ_pos _)) o
    (fun h => (mem_sdiff.mp h).2 eo) high
  have ok (x) (hx : x ∈ X) (y) (hy : y ∈ X) (g : G x y) : c (f x) (f y) ∉ U := by
    intro j
    exact a x hx y hy g (by simp [mask,j])
  refine ⟨f,l,i,fun x hx y hy g j => ok x hx y hy g (mem_insert_of_mem j),?_⟩
  intro x hx y hy g u hu v hv k z
  exact e x hx y hy g u hu v hv k (by simp only [mask,if_neg (ok x hx y hy g),
    if_neg (ok u hu v hv k),z])

end Rainbow.Union
