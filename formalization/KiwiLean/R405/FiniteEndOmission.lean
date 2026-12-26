import KiwiLean.R405.FiniteValence
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Fintype.EquivFin

/-! # Finite valence precludes a recurrent dense end

Unlike Picard's theorem this is topological: a finite-to-one open map cannot have
dense image on every member of a countable shrinking punctured end. -/
namespace KiwiLean.R405
open Set Filter Topology

theorem fiberAtMost_finite {X Y : Type*} {f : X → Y} {y : Y} {d : ℕ}
    (h : FiberAtMost f y d) : (f ⁻¹' {y}).Finite := by
  by_contra hn
  let e := Set.Infinite.natEmbedding (f ⁻¹' {y}) hn
  let v (i : Fin (d+1)) : X := e i.val
  exact h v (fun i => (e i.val).2) (fun i j he => Fin.ext (e.injective (Subtype.ext he)))

/-- A genuinely omitted neighborhood at some end stage; even the common fiber bound
is unnecessary. Finiteness is needed only on the union of the neighborhoods. -/
theorem finite_end_omission {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y]
    (f : X → Y) (x : X) (U : ℕ → Set X) (hx : ∀ n, x ∉ U n)
    (hsmall : ∀ V ∈ 𝓝 x, ∃ n, U n ⊆ V) (ho : ∀ n, IsOpen (f '' U n))
    (hf : ∀ y, ((⋃ n, U n) ∩ f ⁻¹' {y}).Finite) :
    ∃ n y, y ∉ closure (f '' U n) := by
  classical
  by_contra! h
  have hd : ∀ n, Dense (f '' U n) := h
  obtain ⟨y,hy⟩ := (dense_iInter_of_isOpen_nat ho hd).nonempty
  let F := (⋃ n, U n) ∩ f ⁻¹' {y}
  have hxF : x ∉ F := fun hxF => (mem_iUnion.mp hxF.1).elim fun n hn => hx n hn
  obtain ⟨n,hs⟩ := hsmall Fᶜ ((hf y).isClosed.isOpen_compl.mem_nhds hxF)
  obtain ⟨w,hw,hwy⟩ := mem_iInter.mp hy n
  exact (hs hw) ⟨mem_iUnion.mpr ⟨n,hw⟩,hwy⟩

#print axioms finite_end_omission
end KiwiLean.R405
