import Rainbow.Forcing

/-! Simultaneous deletions of vertices, colours and arbitrary pairs. -/
open Filter Finset
namespace Rainbow.Union

def Survives {W V C : Type*} (c : V → V → C) (S : Finset V)
    (F : Finset C) (Q : Finset (V × V)) (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ f : W → V, (∀ x ∈ X, f x ∈ S) ∧ Set.InjOn f ↑X ∧
    (∀ x ∈ X, ∀ y ∈ X, G x y → c (f x) (f y) ∉ F ∧ (f x,f y) ∉ Q) ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)

variable {W : Type*} {V C : Type} {X : Finset W} {G : W → W → Prop}
    {c : V → V → C} {S D : Finset V} {B F : Finset C} {Q : Finset (V × V)}
    {r h b A n k : ℕ} {mid : Bool}

theorem Survives.safe (p : Survives c S F Q X G) : Safe c S F X G := by
  obtain ⟨f,l,i,a,e⟩ := p
  exact ⟨f,l,i,fun x hx y hy g => (a _ hx _ hy g).1,e⟩

lemma deletion_charge (room : n^2 ≤ b^3) {d : ℕ} (few : d^3 ≤ h^3*n) :
    d*n ≤ h*b^2 := by
  have z : (d*n)^3 ≤ (h*b^2)^3 := calc
    _ = d^3*n^3 := mul_pow ..
    _ ≤ h^3*n*n^3 := Nat.mul_le_mul_right _ few
    _ = h^3*(n^2)^2 := by ring
    _ ≤ h^3*(b^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)
    _ = _ := by ring
  exact le_of_not_gt fun e => (not_le.mpr (Nat.pow_lt_pow_left e (by decide : (3:ℕ) ≠ 0))) z

noncomputable def resilienceCost (r h : ℕ) := r*(2*h+1)^2 + (6*h+2)

variable [DecidableEq V] [DecidableEq C] [Fintype C]

/-- The deleted relation Q need not be homogeneous in colour or in location. -/
theorem Cert.resilient (p : Cert mid X G r) (H : Caps c S B b A)
    (w : Window mid S.card b A) (o : C)
    (vertices : D.card^3 ≤ h^3*S.card) (colors : F.card ≤ h)
    (sym : ∀ x y, (x,y) ∈ Q → (y,x) ∈ Q) (edges : Q.card ≤ 2*h*A)
    (big : (resilienceCost r h:ℝ)*cost S.card b A < mass c S B) :
    Survives c (S \ D) F Q X G := by
  classical
  let T := S \ D
  let m := 2*h+1
  let U := insert o F
  let Z := pairs c S U ∪ Q
  let mark := fun x y => c x y ∈ U ∨ (x,y) ∈ Q
  let d := fun x y => if mark x y then o else c x y
  have sub : T ⊆ S := sdiff_subset
  have mp : 1 ≤ m := Nat.succ_pos _
  have ink : o ∈ U := mem_insert_self ..
  have charge : Z.card ≤ 2*m*A := by
    have u := (mass_bound c S U A (fun i _ => H.all i)).trans
      (Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.add_le_add_right colors _)))
    apply (card_union_le _ _).trans
    change mass c S U + _ ≤ _
    unfold m
    linarith only [u,edges]
  have one (i : C) (ne : i ≠ o) : mass d T {i} ≤ mass c S {i} := by
    apply card_le_card
    rintro ⟨x,y⟩ e
    obtain ⟨hx,hy,xy,a⟩ := mem_pairs.mp e
    have j := mem_singleton.mp a
    unfold d at j
    split at j
    · exact (ne j.symm).elim
    exact mem_pairs.mpr ⟨sub hx,sub hy,xy,mem_singleton.mpr j⟩
  have cap : Caps d T (B \ U) (m*b) (m*A) := by
    refine ⟨?_,Nat.mul_pos mp H.pos,?_,?_,?_⟩
    · intro x y
      have e : (x,y) ∈ Q ↔ (y,x) ∈ Q := ⟨sym x y,sym y x⟩
      simp only [d,mark,H.sym x y,e]
    · rw [mul_pow]
      exact Nat.mul_le_mul (by rw [sq];exact Nat.le_mul_of_pos_left _ mp) H.sq
    · intro i
      by_cases e : i = o
      · subst i
        rw [← mul_assoc]
        apply le_trans _ charge
        apply card_le_card
        rintro ⟨x,y⟩ a
        obtain ⟨hx,hy,xy,b'⟩ := mem_pairs.mp a
        have j := mem_singleton.mp b'
        have marked : mark x y := by
          by_contra no
          rw [show d x y = c x y from if_neg no] at j
          exact no (.inl (j.symm ▸ ink))
        exact mem_union.mpr (marked.imp_left fun a => mem_pairs.mpr ⟨sub hx,sub hy,xy,a⟩)
      exact (one i e).trans ((H.all i).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ mp)))
    intro i hi
    obtain ⟨a,b'⟩ := mem_sdiff.mp hi
    exact (one i (fun e => b' (e.symm ▸ ink))).trans ((H.small i a).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ mp)))
  have inc : pairs c T B ⊆ pairs d T (B \ U) ∪ Z := by
    rintro ⟨x,y⟩ e
    obtain ⟨hx,hy,xy,a⟩ := mem_pairs.mp e
    by_cases j : mark x y
    · exact mem_union_right _ (mem_union.mpr
        (j.imp_left fun t => mem_pairs.mpr ⟨sub hx,sub hy,xy,t⟩))
    apply mem_union_left
    apply mem_pairs.mpr
    exact ⟨hx,hy,xy,by rw [show d x y = c x y from if_neg j]
                       exact mem_sdiff.mpr ⟨a,fun t => j (.inl t)⟩⟩
  have loss : mass c S B ≤ mass d T (B \ U) + (6*h+2)*b^2 := by
    have drop := remove_loss H S Subset.rfl D ∅
    simp only [sdiff_empty,card_empty,mul_zero,zero_mul,add_zero] at drop
    have step : mass c T B ≤ mass d T (B \ U) + Z.card :=
      (card_le_card inc).trans (card_union_le ..)
    change mass c S B ≤ mass c T B + 2*D.card*S.card at drop
    unfold m at charge
    linarith only [step,drop,charge,deletion_charge w.room vertices,
      Nat.mul_le_mul_left (2*(2*h+1)) H.sq]
  have paid : (mass c S B:ℝ) ≤ mass d T (B \ U) + (6*(h:ℝ)+2)*b^2 := by exact_mod_cast loss
  have high : (r:ℝ)*cost T.card (m*b) (m*A) < mass d T (B \ U) := by
    have le := (cost_stretch T.card b A mp).trans
      (mul_le_mul_of_nonneg_left (cost_sub sub b A) (sq_nonneg _))
    change ((r*m^2+(6*h+2):ℕ):ℝ)*_ < _ at big
    push_cast at big
    linarith only [paid,big,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left (cost_base S.card b A) (by positivity : (0:ℝ) ≤ 6*(h:ℝ)+2)]
  obtain ⟨f,l,i,a,e⟩ := p cap ((w.sub (card_le_card sub)).stretch mp) o
    (fun u => (mem_sdiff.mp u).2 ink) high
  have ok (x) (hx : x ∈ X) (y) (hy : y ∈ X) (g : G x y) : ¬ mark (f x) (f y) := by
    intro j
    exact a x hx y hy g (by simp [d,j])
  refine ⟨f,l,i,fun x hx y hy g => ⟨fun j => ok x hx y hy g (.inl (mem_insert_of_mem j)),
    fun j => ok x hx y hy g (.inr j)⟩,?_⟩
  intro x hx y hy g u hu v hv k z
  exact e x hx y hy g u hu v hv k (by simp only [d,if_neg (ok x hx y hy g),
    if_neg (ok u hu v hv k),z])

/-- Q is counted in ordered pairs. Its allowance equals h times the mean
colour class in ordinary undirected edge units. -/
theorem resilient_joint (mid : Bool) (r h : ℕ) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊rate mid k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c →
      ∀ (D : Finset (Fin n)) (F : Finset (Fin k)) (Q : Finset (Fin n × Fin n)),
      D.card^3 ≤ h^3*n → F.card ≤ h → (∀ x y, (x,y) ∈ Q → (y,x) ∈ Q) →
      k*Q.card ≤ 2*h*n.choose 2 →
      ∀ (W : Type*) (X : Finset W) (G : W → W → Prop), Cert mid X G r →
        Survives c (univ \ D) F Q X G := by
  obtain ⟨L,p,g⟩ := hard mid (resilienceCost r h)
  refine ⟨L,p,?_⟩
  filter_upwards [g,eventually_ge_atTop 1] with k a hk
  let n := ⌊rate mid k / L⌋₊
  obtain ⟨w,ws,ex,u⟩ := a
  refine ⟨w,ws,ex,?_⟩
  intro c matchC D F Q vertices colors sym edges W X G cert
  obtain ⟨B,b,A,H,win,big⟩ := u c matchC
  have cap : n.choose 2 ≤ k*A := by
    rw [← ws]
    apply le_trans (sum_le_sum (g := fun _ => A) (fun i _ => ?_)) (by simp)
    have z := H.all i
    rw [matchC.2] at z
    exact Nat.le_of_mul_le_mul_left z (by decide : 0 < 2)
  have few : Q.card ≤ 2*h*A := by
    apply Nat.le_of_mul_le_mul_left _ hk
    linarith only [edges,Nat.mul_le_mul_left (2*h) cap]
  exact cert.resilient H (by simpa using win) ⟨0,hk⟩ (by simpa using vertices)
    colors sym few (by simpa using big)

end Rainbow.Union
