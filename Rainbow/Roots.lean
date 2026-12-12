import Rainbow.Grow
import Rainbow.Radial
import Rainbow.BigSpoke
import Rainbow.MassBound

/-!
# Finding many interchangeable roots

A failed rooted extension at each vertex gives different forbidden sets
and possibly different missing lengths. The same two counting estimates
apply simultaneously to this heterogeneous family.
-/
open Finset
namespace Rainbow
open Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {B : Finset C} {b A h d : ℕ} {c : V → V → C}

noncomputable def rootRate (h : ℕ) :=
  12 + (2*h+1) + spokeRate h + radialRate h + 4*(h*lossRate h (spokeRate h))

theorem block_lists (H : Caps c S B b A) (hh : 3 ≤ h)
    (no : ∀ v ∈ S, ¬ RootSupply c S v h) :
    ∃ D, Lists c S (rootRate h) D b := by
  have each (v) : ∃ D : Finset C, D.card ≤ 2*h+1 ∧
      (v ∈ S → Blocked c S v D h ∧ ∀ i ∉ D, (nbr c S {i} v).card ≤ spokeRate h*b) := by
    by_cases a : v ∈ S
    · obtain ⟨D,size,hit⟩ := choose_block H hh a (no v a)
      exact ⟨D,size,fun _ => hit⟩
    exact ⟨∅,by simp,fun m => (a m).elim⟩
  choose D size all using each
  have bad (v) (a : v ∈ S) := (all v a).1
  refine ⟨D,fun v => (size v).trans (by unfold rootRate;omega),?_,?_,?_,?_⟩
  · intro v hv
    have sm := thin_bound H hv (bad v hv) (size v) (all v hv).2
    apply (Nat.mul_le_mul_left 4 sm).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold rootRate;omega)
  · intro v hv i
    exact (radial_bound H hh size bad v hv i).trans (Nat.mul_le_mul_right _ (by
      unfold rootRate;omega))
  · intro v hv i hi
    exact ((all v hv).2 _ hi).trans (Nat.mul_le_mul_right _ (by unfold rootRate;omega))
  intro v _ u hu y hy t
  by_cases a : c v u ∈ D v
  · exact .inl a
  by_cases e : c v y ∈ D v
  · exact .inr (.inl e)
  by_cases j : c u y ∈ D v
  · exact .inr (.inr (.inl j))
  have r : Blade c S v (y,u) :=
    ⟨hy,hu,t.vr,t.vl,t.lr.symm,t.spokes.symm,
      by change c v y ≠ c y u;rw [H.sym y u];exact t.second,
      by change c v u ≠ c y u;rw [H.sym y u];exact t.first⟩
  exact .inr (.inr (.inr ⟨mem_fault.mpr ⟨hu,y,hy,t,a,e,j⟩,
    mem_fault.mpr ⟨hy,u,hu,r,e,a,by rwa [H.sym y u]⟩⟩))

theorem no_roots (H : Caps c S B b A) (hh : 3 ≤ h)
    (no : ∀ v ∈ S, ¬ RootSupply c S v h) (ha : b ≤ A) (ns : S.card^2 ≤ b^3) :
    (mass c S B : ℝ) ≤ (quadratic (rootRate h) : ℝ)*b^2 +
      (logarithmic (rootRate h) : ℝ)*A*(1+Real.log S.card) := by
  obtain ⟨D,G⟩ := block_lists H hh no
  exact lists_mass H G (by unfold rootRate;omega) ha ns G.lim

omit [DecidableEq C] in
lemma supply_mono {v : V} (p : RootSupply c T v h) (sub : T ⊆ S) : RootSupply c S v h := by
  intro U F u f a l hl lh
  obtain ⟨g,e,cl,vi,ei,m⟩ := p U F u f a l hl lh
  exact ⟨g,e,cl,vi,ei,fun i hi => ⟨sdiff_subset_sdiff sub Subset.rfl (m i hi).1,(m i hi).2⟩⟩

omit [DecidableEq V] in
lemma logCard_mono (incl : T ⊆ S) : Real.log T.card ≤ Real.log S.card := by
  by_cases e : T.card = 0
  · rw [e,Nat.cast_zero,Real.log_zero]
    by_cases a : S.card = 0
    · simp [a]
    exact Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero a))
  exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero e))
    (Nat.cast_le.mpr (card_le_card incl))

noncomputable def roomRate (h d : ℕ) := quadratic (rootRate h) + 2*(5*h*h+2)*d + 2*h + 4

noncomputable def abundant (c : V → V → C) (S : Finset V) (h : ℕ) := by
  classical
  exact S.filter fun v => RootSupply c S v h

omit [DecidableEq C] in
lemma mem_abundant {v : V} : v ∈ abundant c S h ↔ v ∈ S ∧ RootSupply c S v h := by
  classical
  simp only [abundant,mem_filter]

def Excess (c : V → V → C) (S : Finset V) (B : Finset C) (h d b A : ℕ) : Prop :=
  (roomRate h d : ℝ)*b^2 + (logarithmic (rootRate h) : ℝ)*A*(1+Real.log S.card)
    < mass c S B

/-- Either there are enough roots to grow a forest among them, or more
than h of them have large small-colour neighbourhoods in the host. -/
theorem root_choice (H : Caps c S B b A) (hh : 3 ≤ h) (ha : b ≤ A)
    (ns : S.card^2 ≤ b^3) (big : Excess c S B h d b A) :
    (5*h*h+2)*b < (abundant c S h).card ∨
    h < ((abundant c S h).filter fun v => d*b < (nbr c S B v).card).card := by
  let T := abundant c S h
  let U := T.filter fun v => d*b < (nbr c S B v).card
  let X := S \ T
  have ts : T ⊆ S := fun _ a => (mem_abundant.mp a).1
  have xs : X ⊆ S := sdiff_subset
  have no (v) (hv : v ∈ X) (p : RootSupply c X v h) : False :=
    (mem_sdiff.mp hv).2 (mem_abundant.mpr ⟨xs hv,supply_mono p xs⟩)
  have nx : X.card^2 ≤ b^3 := (Nat.pow_le_pow_left (card_le_card xs) _).trans ns
  have cost := no_roots (H.sub xs Subset.rfl) hh no ha nx
  have norm : S.card ≤ b^2 := by
    have le : S.card^2 ≤ (b^2)^2 := ns.trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right H.pos (by decide))
    by_contra! e
    exact (not_lt_of_ge le) (Nat.pow_lt_pow_left e (by decide))
  by_contra! small
  have nT : T.card ≤ (5*h*h+2)*b := small.1
  have nU : U.card ≤ h := small.2
  have bound : (∑ v ∈ T, (nbr c S B v).card) ≤ (5*h*h+2)*b*(d*b) + h*b^2 := by
    calc
      _ ≤ ∑ v ∈ T, (d*b + if d*b < (nbr c S B v).card then b^2 else 0) := by
        apply sum_le_sum
        intro v _
        have z := (card_filter_le S (fun y => v ≠ y ∧ c v y ∈ B)).trans norm
        unfold nbr
        split <;> omega
      _ = T.card*(d*b) + U.card*b^2 := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ nT) (Nat.mul_le_mul_right _ nU)
  have drop := mass_drop H.sym B xs
  have dif : S \ X = T := by
    ext x
    simp only [X,mem_sdiff]
    exact ⟨fun p => by by_contra a;exact p.2 ⟨p.1,a⟩,fun a => ⟨ts a,fun p => p.2 a⟩⟩
  rw [dif] at drop
  have paid : (mass c S B : ℝ) ≤ mass c X B +
      2*((5*(h:ℝ)*h+2)*b*(d*b) + h*b^2) := by
    exact_mod_cast drop.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)
  have logs := mul_le_mul_of_nonneg_left (logCard_mono xs)
    (by positivity : (0:ℝ) ≤ (logarithmic (rootRate h) : ℝ)*A)
  unfold Excess roomRate at big
  push_cast at big
  linarith only [cost,paid,logs,big,sq_nonneg (b:ℝ)]

end Rainbow
