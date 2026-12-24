import KiwiLean.R418.LabelledOccupancy
import KiwiLean.R418.VariableBlockShapes

/-! Count the independent enumeration of occupied components exactly,
including k=0 and the empty tuple, and group by the actual assignment
of positions. This is the k! denominator, which cannot be discarded in
the entire quotient-series step. -/
namespace KiwiLean.R418
open Finset
variable {α β : Type*} (G : Subgroup (Equiv.Perm α)) (π : α→β)

abbrev OccupancyStratum (n k : ℕ) := {o : TupleOrbits G α n // (occupiedLabels π o.out).card=k}

private noncomputable def standardNames {n k : ℕ} (o : OccupancyStratum G π n k) : Fin k ≃ ↑(occupiedLabels π o.val.out) :=
  ((occupiedLabels π o.val.out).equivFinOfCardEq o.property).symm

private theorem occupancy_card_of_names {n k : ℕ} (o : TupleOrbits G α n) (e : Fin k ≃ ↑(occupiedLabels π o.out)) :
    (occupiedLabels π o.out).card=k := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm

noncomputable def namesEquiv (n k : ℕ) : NamedOccupancy G π n k ≃ OccupancyStratum G π n k × Equiv.Perm (Fin k) where
  toFun w := let o : OccupancyStratum G π n k := ⟨w.1,occupancy_card_of_names G π w.1 w.2⟩
             (o,w.2.trans (standardNames G π o).symm)
  invFun v := ⟨v.1.val,v.2.trans (standardNames G π v.1)⟩
  left_inv := by
    rintro ⟨o,e⟩
    let p : OccupancyStratum G π n k := ⟨o,occupancy_card_of_names G π o e⟩
    apply congrArg (Sigma.mk o)
    exact Equiv.ext (fun i=>(standardNames G π p).apply_symm_apply (e i))
  right_inv := by
    rintro ⟨p,e⟩
    refine Prod.ext ?_ ?_
    · rfl
    · exact Equiv.ext (fun i=>(standardNames G π p).symm_apply_apply (e i))

lemma named_occupancy_card (n k : ℕ) : Nat.card (NamedOccupancy G π n k)=Nat.card (OccupancyStratum G π n k)*k.factorial := by
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin _)),Fintype.card_perm,Fintype.card_fin] using Nat.card_congr (namesEquiv G π n k)

lemma positionLabel_surjective {n k : ℕ} (w : NamedOccupancy G π n k) : Function.Surjective (positionLabel G π w) := by
  classical
  intro i
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (show (w.2 i).val∈univ.image (π ∘ w.1.out) from (w.2 i).property)
  refine ⟨j,(namedLabel G π w).injective ?_⟩
  exact (named_position G π w j).trans hj

/-- The non-normalized coefficient estimate before grouping positions
by their block sizes. All functions enter, but non-onto maps correspond
to the empty fibre. No uniform upper bound was imposed on the number of
components themselves. -/
theorem labelled_partition_count (ρ : G →* Equiv.Perm β) (commute : ∀ (g : G) x, π (g.val x)=ρ g (π x))
    (u : ℕ → ℕ) (palette : ∀ (c : β) m, ∃ col : PatchTuples {x | π x=c} m → Fin (u m),
      ∀ x y, col x=col y → ExteriorTupleTypeEq G {x | π x=c} x.val y.val)
    (n k : ℕ) [Finite (TupleOrbits G α n)] [Finite (TupleOrbits ρ.range β k)] :
    Nat.card (OccupancyStratum G π n k)*k.factorial ≤ Nat.card (TupleOrbits ρ.range β k) *
      ∑ f : Fin n→Fin k, ∏ i,u (occupancyFiberSize f i) := by
  classical
  let : Fintype (TupleOrbits G α n) := Fintype.ofFinite _
  let W := NamedOccupancy G π n k
  let lab : W→(Fin n→Fin k) := positionLabel G π
  have split : Nat.card W=∑ f : Fin n→Fin k,Nat.card (NamedOccupancyFiber G π f) :=
    (Nat.card_congr (Equiv.sigmaFiberEquiv lab).symm).trans Nat.card_sigma
  rw [←named_occupancy_card,show Nat.card (NamedOccupancy G π n k)=_ from split,mul_sum]
  apply sum_le_sum
  intro f _
  by_cases onto : Function.Surjective f
  · obtain ⟨emb⟩ := labelled_occupancy_fiber_embed G π ρ commute u palette f onto
    have H := Nat.card_le_card_of_injective emb emb.injective
    simpa only [Nat.card_prod,Nat.card_pi,Nat.card_fin] using H
  · let : IsEmpty (NamedOccupancyFiber G π f) := ⟨fun w => onto (w.property ▸ positionLabel_surjective G π w.val)⟩
    simp

lemma tuple_orbits_sum_strata (n : ℕ) [Finite (TupleOrbits G α n)] :
    Nat.card (TupleOrbits G α n)=∑ j : Fin (n+1),Nat.card (OccupancyStratum G π n j.val) := by
  classical
  let s (o : TupleOrbits G α n) : Fin (n+1) := ⟨(occupiedLabels π o.out).card,Nat.lt_succ_of_le
    (Finset.card_image_le.trans (show (univ : Finset (Fin n)).card≤n by simp))⟩
  have conv (j : Fin (n+1)) : {o // s o=j} ≃ OccupancyStratum G π n j.val :=
    Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)
  calc Nat.card (TupleOrbits G α n)=Nat.card (Σ j,{o // s o=j}) := Nat.card_congr (Equiv.sigmaFiberEquiv s).symm
       _ = ∑ j : Fin (n+1),Nat.card {o // s o=j} := Nat.card_sigma
       _ = _ := sum_congr rfl (fun j _=>Nat.card_congr (conv j))

#print axioms labelled_partition_count
#print axioms tuple_orbits_sum_strata
end KiwiLean.R418
