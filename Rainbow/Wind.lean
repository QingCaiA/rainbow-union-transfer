import Rainbow.Flowers
import Rainbow.FanGraph

/-! Link the standard finite friendship graph to the robust flower lemma. -/
open Finset Filter
namespace Rainbow.Union
open Graph

private abbrev Petals (t : ℕ) := Option (Fin t × Bool)
private noncomputable def petal {t : ℕ} (i : Fin t) (j : ℕ) : Petals t :=
  if j = 1 then some (i,false) else if j = 2 then some (i,true) else none

private theorem blades {t : ℕ} (I : Finset (Fin t)) :
    ∃ (X : Finset (Petals t)) (E : Finset (Petals t × Petals t)),
      Bouquets {none} ∅ X E ∧
      (∀ i b, some (i,b) ∈ X ↔ i ∈ I) ∧
      (∀ i ∈ I, ringEdges 3 (petal i) ⊆ E) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨_,_,.start,by simp,by simp⟩
  | @insert i I fresh ih =>
    obtain ⟨X,E,p,mem,edge⟩ := ih
    have enum (j : ℕ) (hj : j < 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    have inj : Set.InjOn (petal i) ↑(range 3) := by
      intro x hx y hy
      rcases enum _ (mem_range.mp hx) with rfl|rfl|rfl <;>
        rcases enum _ (mem_range.mp hy) with rfl|rfl|rfl <;> simp [petal]
    have fr : ∀ j < 3, j ≠ 0 → petal i j ∉ X := by
      intro j hj ne
      rcases enum j hj with rfl|rfl|rfl
      · contradiction
      · exact fun h => fresh ((mem i false).mp h)
      · exact fun h => fresh ((mem i true).mp h)
    refine ⟨_,_,p.add (by decide : 3 ≤ 3) (petal i) rfl inj (by simp [petal]) fr,?_,?_⟩
    · intro j b
      rw [mem_union,mem j b,mem_insert]
      constructor
      · rintro (u|u)
        · exact .inr u
        obtain ⟨n,hn,h⟩ := mem_image.mp u
        left
        rcases enum _ (mem_range.mp hn) with rfl|rfl|rfl <;> simp [petal] at h <;> exact h.1.symm
      rintro (rfl|u)
      · right
        cases b
        · exact mem_image.mpr ⟨1,by decide,rfl⟩
        · exact mem_image.mpr ⟨2,by decide,rfl⟩
      exact .inl u
    intro j hj
    rcases mem_insert.mp hj with rfl|u
    · exact subset_union_right ..
    exact (edge _ u).trans (subset_union_left ..)

theorem wind_robust (t : ℕ) : Robust false univ (Wind t) := by
  obtain ⟨X,E,p,m,e⟩ := blades (univ : Finset (Fin t))
  have petals (i : Fin t) (j : ℕ) (hj : j < 3) : (petal i j,petal i (j+1)) ∈ E :=
    e i (mem_univ _) (mem_image_of_mem _ (mem_range.mpr hj))
  apply (flower_robust p).restrict
  refine ⟨id,?_,fun _ _ _ _ a => a,?_⟩
  · rintro (_|⟨i,b⟩) _
    · exact p.mono.1 (mem_singleton_self _)
    · exact (m i b).mpr (mem_univ _)
  rintro (_|⟨i,b⟩) _ (_|⟨j,d⟩) _ g
  · exact (wind_loop t _ g).elim
  · cases d
    · exact .inl (petals j 0 (by decide))
    · exact .inr (petals j 2 (by decide))
  · cases b
    · exact .inr (petals i 0 (by decide))
    · exact .inl (petals i 2 (by decide))
  change i = j ∧ b ≠ d at g
  obtain ⟨rfl,ne⟩ := g
  cases b <;> cases d
  · contradiction
  · exact .inl (petals i 1 (by decide))
  · exact .inr (petals i 1 (by decide))
  · contradiction

theorem wind (t : ℕ) (ht : 1 ≤ t) : Matched false univ (Wind t) := by
  refine ⟨wind_robust t,?_⟩
  filter_upwards [upper,eventually_ge_atTop 1] with k up hk n hn w hw
  have size : 800*scale k ≤ n := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (by simpa [factor,rate] using hn))
  obtain ⟨c,sc,m,h⟩ := realize hk (up n size w hw)
  exact ⟨c,sc,m,fun a => h 3 le_rfl (fan_ring sc ht ((wind_iff sc t).mp a))⟩

end Rainbow.Union
