import Rainbow.Square
import Rainbow.Relaxed
import Rainbow.Packing
import Mathlib.Tactic.FinCases

/-! Many disjoint colour pairs on a spine constrain both ends of a page. -/
open Finset
namespace Rainbow.Gem
open Book

set_option linter.unusedSectionVars false
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
    {S : Finset V} {o : C} {x y z w u t : V}

private noncomputable def arcs : Fin 7 → Fin 5 × Fin 5 :=
  [(2,0),(0,1),(2,1),(2,3),(1,3),(2,4),(3,4)].get

private lemma arcs_cover : ∀ i j, square 5 i j →
    ∃ t, arcs t = (i,j) ∨ arcs t = (j,i) := by
  unfold square
  decide

private lemma common : ∀ i j, i ≠ j → ∃ k, square 5 i k ∧ square 5 j k := by
  unfold square
  decide

/-- Apex a, path b-d-e-f. Distinct edge colours already force vertex injectivity. -/
theorem seven (sc : ∀ x y, c x y = c y x) {a b d e f : V}
    (h : [c a b,c b d,c a d,c a e,c d e,c a f,c e f].Nodup)
    (loc : a ∈ S ∧ b ∈ S ∧ d ∈ S ∧ e ∈ S ∧ f ∈ S)
    (ok : o ∉ [c a b,c b d,c a d,c a e,c d e,c a f,c e f]) :
    Safe c S {o} univ (square 5) := by
  let g : Fin 5 → V := [b,d,a,e,f].get
  let L := [c a b,c b d,c a d,c a e,c d e,c a f,c e f]
  have read (i : Fin 7) : c (g (arcs i).1) (g (arcs i).2) = L.get i := by
    fin_cases i <;> rfl
  have pick (i j : Fin 5) (edge : square 5 i j) :
      ∃ t : Fin 7, (arcs t = (i,j) ∨ arcs t = (j,i)) ∧ c (g i) (g j) = L.get t := by
    obtain ⟨t,p⟩ := arcs_cover i j edge
    refine ⟨t,p,?_⟩
    rw [← read]
    rcases p with e'|e' <;> rw [e']
    exact sc _ _
  have unique (i j : Fin 5) (e₁ : square 5 i j) (k l : Fin 5) (e₂ : square 5 k l)
      (eq : c (g i) (g j) = c (g k) (g l)) : (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
    obtain ⟨t,ht,r⟩ := pick i j e₁
    obtain ⟨s,hs,p⟩ := pick k l e₂
    have ts : t = s := (List.nodup_iff_injective_get.mp h) (r.symm.trans (eq.trans p))
    subst s
    rcases ht with ht|ht <;> rcases hs with hs|hs <;>
      have e' := Prod.mk.inj (ht.symm.trans hs)
    · exact .inl e'
    · exact .inr e'
    · exact .inr e'.symm
    · exact .inl e'.symm
  refine ⟨g,?_,?_,?_,fun i _ j _ a' k _ l _ b' => unique i j a' k l b'⟩
  · intro i _
    obtain ⟨ma,mb,md,me,mf⟩ := loc
    fin_cases i <;> first | exact ma | exact mb | exact md | exact me | exact mf
  rotate_left
  · intro i _ j _ edge e'
    obtain ⟨t,_,r⟩ := pick i j edge
    exact ok ((r.symm.trans (mem_singleton.mp e')) ▸ (List.get_mem L t))
  intro i _ j _ eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,e₁,e₂⟩ := common i j ne
  exact (unique i k e₁ j k e₂ (by rw [eq])).elim (fun e' => ne e'.1)
    (fun e' => e₁.1 e'.1)

def Flexible (c : V → V → C) (S : Finset V) (o : C) (x y z : V) :=
  ∀ F : Finset C, F.card ≤ 6 → ∃ w, Valid c S o x y w ∧
    c x w ∉ F ∧ c y w ∉ F ∧ c z w ≠ o

lemma rev (sc : ∀ x y, c x y = c y x) (h : Valid c S o x y z) :
    Valid c S o y x z :=
  ⟨⟨h.1.yv,h.1.xv,h.1.diff.symm,by rw [sc y x]; exact h.1.right,
    by rw [sc y x]; exact h.1.left⟩,h.2.1,h.2.2.2,h.2.2.1⟩

lemma flip (sc : ∀ x y, c x y = c y x) (h : Flexible c S o x y z) :
    Flexible c S o y x z := by
  intro F hF
  obtain ⟨w,p,a,b,d⟩ := h F hF
  exact ⟨w,rev sc p,b,a,d⟩

private lemma bend {z₀ : V} (sc : ∀ x y, c x y = c y x) (hx : x ∈ S) (hy : y ∈ S) (live : c x y ≠ o) (link : c z w ≠ o)
    (p : Flexible c S o x y z₀)
    (hv : Valid c S o x y z) (gv : Valid c S o x y w)
    (a : c x z ≠ c x w) (b : c y z ≠ c x w)
    (j : c z w ≠ c x y) (e : c z w ≠ c x z)
    (f : c z w ≠ c x w) (k : c z w ≠ c y z) :
    Safe c S {o} univ (square 5) := by
  let F := [c x z,c y z,c x w,c z w].toFinset
  obtain ⟨u,rv,s,t',_⟩ := p F ((List.toFinset_card_le _).trans (by simp))
  have r := rv.1
  have h := hv.1
  have g := gv.1
  simp [F] at s t'
  apply seven sc (a := x) (b := u) (d := y) (e := z) (f := w)
  · rw [sc u y]
    simp [r.diff,r.left,r.right,s.1,s.2.1,s.2.2.1,s.2.2.2,t'.1,t'.2.1,t'.2.2.1,t'.2.2.2,
      h.left.symm,h.right.symm,g.left.symm,j.symm,h.diff,a,e.symm,b,k.symm,f.symm]
  · exact ⟨hx,rv.2.1,hy,hv.2.1,gv.2.1⟩
  · rw [sc u y]
    simp [Ne.symm rv.2.2.1,Ne.symm rv.2.2.2,Ne.symm live,Ne.symm hv.2.2.1,
      Ne.symm hv.2.2.2,Ne.symm gv.2.2.1,Ne.symm link]

private lemma detour {z₀ : V} (sc : ∀ x y, c x y = c y x)
    (bad : ¬ Safe c S {o} univ (square 5)) (hx : x ∈ S) (hy : y ∈ S) (live : c x y ≠ o) (link : c z w ≠ o)
    (p : Flexible c S o x y z₀)
    (hv : Valid c S o x y z) (gv : Valid c S o x y w)
    (a : c x z ≠ c x w) (b : c y z ≠ c x w) (d : c x z ≠ c y w)
    (l : c y z ≠ c y w) (j : c z w ≠ c x y) : c z w = c x z ∨ c z w = c x w := by
  have h := hv.1
  have g := gv.1
  by_contra! u'
  by_cases k : c z w = c y z
  · have e : c w z ≠ c y w := by
      intro eq
      exact l (k.symm.trans ((sc z w).trans eq))
    exact bad (bend sc hx hy live (by rw [sc w z];exact link) p gv hv a.symm d.symm
      (by rw [sc w z];exact j) (by rw [sc w z]; exact u'.2)
      (by rw [sc w z];exact u'.1) e)
  exact bad (bend sc hx hy live link p hv gv a b j u'.1 u'.2 k)

/-- Two colour-disjoint pages on a rich spine have their joining edge in its colour. -/
theorem join_colour (sc : ∀ x y, c x y = c y x)
    (bad : ¬ Safe c S {o} univ (square 5)) (hx : x ∈ S) (hy : y ∈ S) (live : c x y ≠ o) (link : c z w ≠ o)
    (p : Flexible c S o x y z)
    (hv : Valid c S o x y z) (gv : Valid c S o x y w)
    (a : c x z ≠ c x w) (b : c y z ≠ c x w) (d : c x z ≠ c y w)
    (l : c y z ≠ c y w) : c z w = c x y := by
  have h := hv.1
  have g := gv.1
  by_contra j
  have v := detour sc bad hx hy live link p hv gv a b d l j
  have u' := detour sc bad hy hx (by rw [sc y x];exact live) link (flip sc p) (rev sc hv) (rev sc gv)
    l d b a (by rw [sc y x];exact j)
  rcases v with v|v <;> rcases u' with u'|u' <;> have e := v.symm.trans u'
  · exact h.diff e
  · exact d e
  · exact b e.symm
  · exact g.diff e

/-- Compare two rich spines through x having the same page z. -/
theorem compare_spines (sc : ∀ x y, c x y = c y x)
    (bad : ¬ Safe c S {o} univ (square 5))
    (hx : x ∈ S) (hy : y ∈ S) (live : c x y ≠ o)
    (p : Flexible c S o x y z) (hv : Valid c S o x y z)
    (hu : u ∈ S) (live2 : c x u ≠ o) (r : Flexible c S o x u z) (gv : Valid c S o x u z) :
    c x u = c x y ∨ c x u = c y z := by
  have h := hv.1
  have g := gv.1
  by_contra! j
  let F := [c x z,c y z,c x u].toFinset
  obtain ⟨w,mv,a,b,zw⟩ := p F ((List.toFinset_card_le _).trans (by simp))
  simp [F] at a b
  have m := mv.1
  have wz := join_colour sc bad hx hy live zw p hv mv (Ne.symm a.1) (Ne.symm a.2.1) (Ne.symm b.1) (Ne.symm b.2.1)
  let G := [c x z,c u z,c x y,c y z,c x w,c y w].toFinset
  obtain ⟨t,nv,d,e,zt⟩ := r G ((List.toFinset_card_le _).trans (by simp))
  simp [G] at d e
  have n := nv.1
  have tz := join_colour sc bad hx hu live2 zt r gv nv (Ne.symm d.1) (Ne.symm d.2.1) (Ne.symm e.1) (Ne.symm e.2.1)
  apply bad
  apply seven sc (a := z) (b := t) (d := x) (e := w) (f := y)
  · rw [tz,sc t x,sc z x,wz,sc z y,sc w y]
    simp [n.left.symm,g.left.symm,j.1,(Ne.symm a.2.2),j.2,(Ne.symm b.2.2),d.1,d.2.2.1,
      d.2.2.2.2.1,d.2.2.2.1,d.2.2.2.2.2,h.left,(Ne.symm a.1),h.diff,(Ne.symm b.1),
      m.left.symm,h.right.symm,m.right.symm,a.2.1,m.diff,(Ne.symm b.2.1)]


  · exact ⟨hv.2.1,nv.2.1,hx,mv.2.1,hy⟩
  · rw [sc t x,sc z x,sc z y,sc w y]
    simp [Ne.symm zt,Ne.symm nv.2.2.1,Ne.symm hv.2.2.1,Ne.symm zw,Ne.symm mv.2.2.1,
      Ne.symm hv.2.2.2,Ne.symm mv.2.2.2]

end Rainbow.Gem
