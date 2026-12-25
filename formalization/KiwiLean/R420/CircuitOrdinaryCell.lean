import KiwiLean.R420.RawInertia
import KiwiLean.R420.LowDegreeHR
import KiwiLean.R420.CircuitFrozenChambers
import KiwiLean.R420.CircuitChamberData
import KiwiLean.R420.CircuitPhysicalWallHR

/-! No change in index inside a genuine chamber. A simple support has the
same face table throughout a two-sided interval in *any* support direction.
On a connected region with a fixed table, a real polytopal vertex-figure
argument provides the required Lefschetz regularity on the normalized
chart. Undo its positive diagonal scaling and transfer the actual signed
indices. No definiteness theorem in the current dimension is used. -/
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module Filter
open scoped Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ} {θ : Fin d→V→ℝ}

local notation "H" => (Submodule.span ℝ (Set.range θ))

theorem regular_faces_local (R : RowFrame H d) (t b : V→ℝ)
    (simple : ∀z : Nodes H t,(active t z.val).card=d) :
    ∀ᶠ h : ℝ in 𝓝 0,∀S,basisFace R (t+h • b) S ↔ basisFace R t S := by
  classical
  filter_upwards [stable_bases R t b] with h stable
  have bf (F : Bases V d) : Feasible (t+h • b) (R.row F (t+h • b)) ↔ Feasible t (R.row F t) := by
    rw [stable]
    refine ⟨And.left,fun live=>⟨live,?_⟩⟩
    have sub : F.val⊆active t (R.row F t) := fun j hj=>mem_active.mpr (R.on_basis F t j hj)
    let z : Nodes H t := ⟨R.row F t,live,fun x y eq=>R.determines F x y (fun j hj=>eq j (sub hj))⟩
    have eq : F.val=active t (R.row F t) := Finset.eq_of_subset_of_card_le sub ((simple z).le.trans F.property.ge)
    intro j hj
    have inside : j∈F.val := eq ▸ hj
    rw [slack,R.on_basis F b j inside,sub_self,mul_zero]
  intro S
  constructor <;> rintro ⟨F,ok,sub⟩
  · exact ⟨F,(bf F).mp ok,sub⟩
  exact ⟨F,(bf F).mpr ok,sub⟩

end KiwiLean.R420.DualPivot

namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Signature Module Filter
open scoped Topology
set_option autoImplicit false
universe w
variable {V W : Type w} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
    {d e : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

omit [DecidableEq W] in
theorem physical_frame_from_table (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (f : W↪V) (Δ : Complex W) (s : V→ℝ)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0) (positive : ∀j,0<s j)
    (simple : ∀z : DualPivot.Nodes H s,(DualPivot.active s z.val).card=d)
    (live : ∀j,j∈Set.range f ↔ DualPivot.Contact H s j)
    (table : ∀S,sideFace f Δ S ↔ DualPivot.basisFace R s S) :
    let ψ := rowChart θ f s
    Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 ψ))) ∧
     Centered ψ ∧ finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 ψ)))=d+1 := by
  obtain ⟨bd,z,rank⟩ := DualPivot.chamber_chart R dim f live center positive simple
  refine ⟨?_,z,rank⟩
  intro S
  have same := (mapped_physical_face f Δ S).symm.trans (table _)
  exact same.trans (bd S)

set_option maxHeartbeats 600000 in
theorem ordinary_chamber_indices (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (f : W↪V) (Δ : Complex W) (K : Set (V→ℝ)) (conn : IsPreconnected K)
    (a b : V→ℝ) (ha : a∈K) (hb : b∈K)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (cell : ∀s∈K,(∀j,0<s j) ∧ (∀z : DualPivot.Nodes H s,(DualPivot.active s z.val).card=d) ∧
      (∀j,j∈Set.range f ↔ DualPivot.Contact H s j) ∧
      (∀S,sideFace f Δ S ↔ DualPivot.basisFace R s S))
    (edge : e+1=d) (lower : HRIn.{w} e)
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (pt : PositiveTrace Δ (rowOn θ f) tr)
    (i r : ℕ) (size : i+i+r=d) :
    Inertia (rawSigned Δ (rowOn θ f) (b∘f) tr i r)
      (pos (rawSigned Δ (rowOn θ f) (a∘f) tr i r))
      (neg (rawSigned Δ (rowOn θ f) (a∘f) tr i r)) := by
  have data (s) (mem : s∈K) := physical_frame_from_table R dim f Δ s center
    (cell s mem).1 (cell s mem).2.1 (cell s mem).2.2.1 (cell s mem).2.2.2
  obtain ⟨p,z,_⟩ := data a ha
  have ip := chart_interpolates_original Δ f a (fun j=>((cell a ha).1 _).ne') (Section.interpolate p z)
  have co : Continuous (fun s : V→ℝ=>s∘f) := continuous_pi fun j=>continuous_apply (f j)
  apply transfer_support ip pt.1 size (conn.image _ co.continuousOn) _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨p,z,rank⟩ := data s hs
  exact chart_regular f s (fun j=>(cell s hs).1 _) Δ i r
    (by
      by_cases big : 3≤d
      · exact Figure.hard p z rank big edge lower i r size
      exact hard_small p z rank (by omega) i r size)

#print axioms DualPivot.regular_faces_local
#print axioms ordinary_chamber_indices
end KiwiLean.R420.Wall
