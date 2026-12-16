import KiwiLean.R412.AverageJoin

/-!
# R412: the exact-radius base case

Delete a deepest vertex, recurse, and add back one predecessor edge.
The trimmed layer keeps its original rank on every remaining vertex.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Stretch.Cone.Layer

variable {X : Type*} {G : SimpleGraph X} {o x : X} {S : Finset X} {R : ℕ}

def trim (L : Layer G S o R) (hne : x ≠ o) (hmax : ∀ u ∈ S, L.rank u ≤ L.rank x) :
    Layer G (S.erase x) o R where
  rank := L.rank
  root := mem_erase.mpr ⟨hne.symm,L.root⟩
  zero := L.zero
  cap _ hx := L.cap _ (mem_erase.mp hx).2
  step _ hx _ hy := L.step _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2
  prev u hu hn := by
    obtain ⟨y,hy,ha,he⟩ := L.prev u (mem_erase.mp hu).2 hn
    refine ⟨y,mem_erase.mpr ⟨?_,hy⟩,ha,he⟩
    have := hmax u (mem_erase.mp hu).2
    rintro rfl
    omega

theorem bfs (L : Layer G S o R) :
    ∃ Q : SimpleGraph X, Fit G S o Q ∧ ∀ x ∈ S, Q.dist x o ≤ L.rank x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image L.rank ⟨o,L.root⟩
    by_cases hne : x = o
    · subst x
      have he (u : X) (hu : u ∈ S) : u = o := by
        by_contra hn
        obtain ⟨y,_,_,hp⟩ := L.prev u hu hn
        have := hmax u hu
        rw [L.zero] at this
        omega
      have hS : S = {o} := by
        ext u
        rw [mem_singleton]
        exact ⟨he u,fun h => h ▸ L.root⟩
      refine ⟨⊥,hS ▸ Fit.single G o,fun u hu => ?_⟩
      rw [he _ hu,dist_self]
      exact Nat.zero_le _
    obtain ⟨y,hy,ha,he⟩ := L.prev x hx hne
    have hy' : y ∈ S.erase x := mem_erase.mpr ⟨ha.ne.symm,hy⟩
    obtain ⟨P,hP,hp⟩ := ih _ (erase_ssubset hx) (L.trim hne hmax)
    have hQ := hP.join (Fit.single G x)
      (disjoint_singleton_right.mpr (notMem_erase _ _)) hy' ha
    rw [show S.erase x ∪ {x} = S by simp [hx]] at hQ
    refine ⟨_,hQ,?_⟩
    intro u hu
    by_cases hu' : u = x
    · subst u
      have h := hP.glue_dist (Fit.single G x) hy' ha (mem_singleton_self _)
      rw [dist_self] at h
      have : P.dist y o ≤ L.rank y := hp y hy'
      omega
    have hue := mem_erase.mpr ⟨hu',hu⟩
    exact ((hP.reach _ hue).dist_anti (glue_left ..)).trans (hp u hue)

#print axioms bfs
end KiwiLean.R412.Stretch.Cone.Layer
