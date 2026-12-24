import KiwiLean.R399.Traces
import KiwiLean.R399.FirmReach

/-! R399 / Drabik et al., Lemma 5.3: for a fixed source block,
a trace over transverse representatives is determined by the
representatives that actually see both colors on the source block. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V P : Type*}

noncomputable def mixedColumns (row : V → V → Prop) (source target : Finset V) :
    Finset V :=
  target.filter fun x => ∃ a ∈ source, ∃ b ∈ source, row a x ≠ row b x

theorem trace_agrees_of_mixed_agrees (row : V → V → Prop) (source target : Finset V)
    {u v : V} (hu : u ∈ source) (hv : v ∈ source)
    (h : Agree row (mixedColumns row source target) u v) : Agree row target u v := by
  intro x hx
  by_contra hn
  exact hn (h x (mem_filter.mpr ⟨hx,u,hu,v,hv,hn⟩))

theorem card_traces_le_pow_mixed (row : V → V → Prop) (source target : Finset V) :
    (source.image (trace row target)).card ≤ 2^(mixedColumns row source target).card := by
  classical
  let k := mixedColumns row source target
  have eq : (source.image (trace row target)).image (fun t => t ∩ k) =
      source.image (trace row k) := by
    rw [image_image]
    have points (u : V) : trace row target u ∩ k = trace row k u := by
      ext x
      simp only [mem_inter,mem_trace]
      exact ⟨fun ⟨⟨_,hy⟩,hx⟩ => ⟨hx,hy⟩,
        fun ⟨hx,hy⟩ => ⟨⟨(mem_filter.mp hx).1,hy⟩,hx⟩⟩
    exact image_congr (fun u _ => points u)
  have inj : Set.InjOn (fun t : Finset V => t ∩ k) (source.image (trace row target) : Set (Finset V)) := by
    intro x hx y hy same
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    change trace row target u ∩ k = trace row target v ∩ k at same
    apply (agree_iff_trace row).mp
    apply trace_agrees_of_mixed_agrees row source target hu hv
    apply (agree_iff_trace row).mpr
    -- Restriction to k agrees pointwise on the two original rows.
    ext z
    constructor <;> intro hz
    · obtain ⟨hk,hr⟩ := (mem_trace row).mp hz
      have hh : z ∈ trace row target u ∩ k :=
        mem_inter.mpr ⟨(mem_trace row).mpr ⟨(mem_filter.mp hk).1,hr⟩,hk⟩
      rw [same] at hh
      exact (mem_trace row).mpr ⟨hk,((mem_trace row).mp (mem_inter.mp hh).1).2⟩
    · obtain ⟨hk,hr⟩ := (mem_trace row).mp hz
      have hh : z ∈ trace row target v ∩ k :=
        mem_inter.mpr ⟨(mem_trace row).mpr ⟨(mem_filter.mp hk).1,hr⟩,hk⟩
      rw [← same] at hh
      exact (mem_trace row).mpr ⟨hk,((mem_trace row).mp (mem_inter.mp hh).1).2⟩
  have sub : source.image (trace row k) ⊆ k.powerset := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (filter_subset _ _)
  calc
    _ = ((source.image (trace row target)).image (fun t => t ∩ k)).card :=
      (card_image_of_injOn inj).symm
    _ = (source.image (trace row k)).card := congrArg card eq
    _ ≤ k.powerset.card := card_le_card sub
    _ = _ := card_powerset k

#print axioms card_traces_le_pow_mixed

end KiwiLean.R399
