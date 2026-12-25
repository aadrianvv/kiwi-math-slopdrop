import KiwiLean.R420.CircuitPhysicalCharts
import KiwiLean.R420.CircuitOneWall

/-! # The real invariant transfers across a single exposed circuit
The positive and negative simple chambers can each use arbitrary active
vertex labels. We choose a genuine geometric representative on one side,
compare the two actual traces near their shared wall, and then transport
the physical indices throughout both connected sets. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature Module Filter
open scoped Topology
set_option autoImplicit false
universe w
variable {V W U : Type w} [Fintype V] [DecidableEq V]
    {d e : ℕ} {θ : Fin d→V→ℝ} {C : Finset V} {t b c : V→ℝ} {w₀ : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => DualPivot.Nodes H t

theorem positive_near_witness {P : ℝ→Prop} (h : ∀ᶠ u in 𝓝 0,0<u→P u) :
    ∃u,0<u ∧ P u := by
  have hh : ∀ᶠ u : ℝ in 𝓝[>] 0,0<u→P u := h.filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ u : ℝ in 𝓝[>] 0,0<u := self_mem_nhdsWithin
  have pp : ∀ᶠ u : ℝ in 𝓝[>] 0,0<u ∧ P u := by
    filter_upwards [pos,hh] with u hu pu using ⟨hu,pu hu⟩
  exact pp.exists

def SimplePositive (θ : Fin d→V→ℝ) (s : V→ℝ) : Prop :=
  (∀j,0<s j) ∧ ∀z : DualPivot.Nodes (Submodule.span ℝ (Set.range θ)) s,(DualPivot.active s z.val).card=d

theorem chart_basis [Fintype W] [DecidableEq W] [Nonempty W]
    (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (s : V→ℝ) (center : ∀x : H,(∀j,x.val j≤0) → x=0) (regular : SimplePositive θ s)
    (f : W↪V) (Δ : Complex W) (pres : ActualChart R s f Δ) :
    Nonempty (Shell Δ d) ∧ Interpolates Δ (rowOn θ f) := by
  obtain ⟨p,z,full⟩ := physical_frame_from_table R dim f Δ s center regular.1 regular.2 pres.1 pres.2
  have ip := Section.interpolate p z
  have rank := Section.dim full
  obtain ⟨P⟩ := Facet.samples ip rank
  exact ⟨P.shell p z rank,chart_interpolates_original Δ f s (fun j=>(regular.1 _).ne') ip⟩

theorem connected_flip_compare [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype U] [DecidableEq U] [Nonempty U]
    (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d) (size : C.card=d+1) (edge : e+1=d) (big : 2≤d)
    (circ : NormalizedRelation θ C w₀ c) (sing : N) (tightC : DualPivot.active t sing.val=C)
    (simple : ∀z : N,z≠sing → (DualPivot.active t z.val).card=d)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0) (dir : 0<value c b)
    (order : (DualPivot.minusPart C c).card ≤ (DualPivot.plusPart C c).card) (lower : HRIn.{w} e)
    (K L : Set (V→ℝ)) (kc : IsPreconnected K) (lc : IsPreconnected L)
    (ks : ∀s∈K,SimplePositive θ s) (ls : ∀s∈L,SimplePositive θ s)
    (near : ∀ᶠ h : ℝ in 𝓝 0,0<h→t+h • b∈K ∧ t+h • (-b)∈L)
    {p m : V→ℝ} (pk : p∈K) (ml : m∈L) (f : W↪V) (g : U↪V) (Δ : Complex W) (Γ : Complex U)
    (cf : ActualChart R p f Δ) (cg : ActualChart R m g Γ)
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ)
    (pt : PositiveTrace Δ (rowOn θ f) tr) (pu : PositiveTrace Γ (rowOn θ g) τ)
    (i r : ℕ) (degree : i+i+r=d) :
    correctIndices Δ (rowOn θ f) tr (p∘f) i r ↔ correctIndices Γ (rowOn θ g) τ (m∘g) i r := by
  obtain ⟨⟨sh⟩,ip⟩ := chart_basis R dim p center (ks _ pk) f Δ cf
  obtain ⟨⟨so⟩,iq⟩ := chart_basis R dim m center (ls _ ml) g Γ cg
  have side := actual_one_wall (W:=W) (U:=U) R dim size edge big circ sing tightC simple positive center dir order lower
  have paired : ∀ᶠ h : ℝ in 𝓝 0,0<h → ∀ᶠ v : ℝ in 𝓝 0,0<v →
      (correctIndices Δ (rowOn θ f) tr ((t+v • b)∘f) i r ↔ correctIndices Γ (rowOn θ g) τ ((t+v • (-b))∘g) i r) := by
    filter_upwards [near,side] with h cell pass
    intro hp
    obtain ⟨ph,mh⟩ := cell hp
    have cp := chart_const R K kc center (fun s hs=>(ks s hs).2) pk ph f Δ cf
    have cm := chart_const R L lc center (fun s hs=>(ls s hs).2) ml mh g Γ cg
    exact pass hp f g Δ Γ tr τ pt pu ip iq sh so cm.1 cp.2 cm.2 i r degree
  obtain ⟨_,_,test⟩ := positive_near_witness paired
  have both : ∀ᶠ v : ℝ in 𝓝 0,0<v → t+v • b∈K ∧ t+v • (-b)∈L ∧
      (correctIndices Δ (rowOn θ f) tr ((t+v • b)∘f) i r ↔ correctIndices Γ (rowOn θ g) τ ((t+v • (-b))∘g) i r) := by
    filter_upwards [near,test] with v cells jump using fun pos=>⟨(cells pos).1,(cells pos).2,jump pos⟩
  obtain ⟨v,_,ph,mh,jump⟩ := positive_near_witness both
  have pp := chart_index_const R dim edge lower K kc center (fun s hs=>(ks s hs).1) (fun s hs=>(ks s hs).2)
    pk ph f Δ cf tr pt i r degree
  have mm := chart_index_const R dim edge lower L lc center (fun s hs=>(ls s hs).1) (fun s hs=>(ls s hs).2)
    ml mh g Γ cg τ pu i r degree
  exact pp.symm.trans (jump.trans mm)

theorem good_across_components (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d) (size : C.card=d+1)
    (edge : e+1=d) (big : 2≤d) (circ : NormalizedRelation θ C w₀ c) (sing : N)
    (tightC : DualPivot.active t sing.val=C) (simple : ∀z : N,z≠sing → (DualPivot.active t z.val).card=d)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0) (dir : 0<value c b)
    (order : (DualPivot.minusPart C c).card ≤ (DualPivot.plusPart C c).card) (lower : HRIn.{w} e)
    (K L : Set (V→ℝ)) (kc : IsPreconnected K) (lc : IsPreconnected L)
    (ks : ∀s∈K,SimplePositive θ s) (ls : ∀s∈L,SimplePositive θ s)
    (near : ∀ᶠ h : ℝ in 𝓝 0,0<h→t+h • b∈K ∧ t+h • (-b)∈L)
    {p m : V→ℝ} (pk : p∈K) (ml : m∈L) : GoodAt R p ↔ GoodAt R m := by
  classical
  constructor
  · intro good U _ _ _ g Γ cg τ pu i r degree
    let _ : Nonempty (lives H p) := some_live dim (by omega) p center (ks _ pk).1
    obtain ⟨Δ,tr,cf,pt,_⟩ := canonical_chart R dim (by omega) p center (ks _ pk).1 (ks _ pk).2
    exact (connected_flip_compare R dim size edge big circ sing tightC simple positive center dir order lower
      K L kc lc ks ls near pk ml _ g Δ Γ cf cg tr τ pt pu i r degree).mp
      (good _ _ Δ cf tr pt i r degree)
  intro good W _ _ _ f Δ cf tr pt i r degree
  let _ : Nonempty (lives H m) := some_live dim (by omega) m center (ls _ ml).1
  obtain ⟨Γ,τ,cg,pu,_⟩ := canonical_chart R dim (by omega) m center (ls _ ml).1 (ls _ ml).2
  exact (connected_flip_compare R dim size edge big circ sing tightC simple positive center dir order lower
    K L kc lc ks ls near pk ml f _ Δ Γ cf cg tr τ pt pu i r degree).mpr
    (good _ _ Γ cg τ pu i r degree)

#print axioms good_across_components
end KiwiLean.R420.Wall
