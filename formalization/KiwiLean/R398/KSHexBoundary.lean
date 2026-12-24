import KiwiLean.R398.KSHexColors
import KiwiLean.R398.KSComponents
import KiwiLean.R398.KSHexEmbed

/-! # The exposed boundary is a single simple honeycomb cycle
Components of the all-blue boundary cut yield even configurations.
Reconstructing the colors of such a component makes them constant
throughout the original connected domain. Hence all exposed sides
belong to one component. This does not assume boundary connectedness. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped BigOperators Classical
noncomputable section

def exposedBits (V : Set Site) [Finite V] : LoopFibre (graph V) 0 :=
  colorLoop (fun _ => 1)

def MeetsBoundary {V : Set Site} [Finite V] (x : Vertex V) : Prop :=
  ∃ e, (graph V).picked (exposedBits V).val x e

theorem exposedBits_interior {V : Set Site} [Finite V] {e : Edge V}
    (a : face₀ e.val.1∈V) (b : face₁ e.val.1∈V) : (exposedBits V).val e=0 := by
  change colorDiff (fun _ : V => (1 : ZMod 2)) e=0
  rw [colorDiff,extColors_inside _ a,extColors_inside _ b]
  exact ZModModule.add_self _

theorem exposedBits_one_iff {V : Set Site} [Finite V] (e : Edge V) :
    (exposedBits V).val e=1 ↔
      (face₀ e.val.1∈V ∧ face₁ e.val.1∉V) ∨ (face₁ e.val.1∈V ∧ face₀ e.val.1∉V) := by
  change colorDiff (fun _ : V => (1 : ZMod 2)) e=1 ↔ _
  unfold colorDiff
  by_cases a : face₀ e.val.1∈V <;> by_cases b : face₁ e.val.1∈V
  · rw [extColors_inside _ a,extColors_inside _ b]
    have eq : (1:ZMod 2)+1=0 := ZModModule.add_self _
    simp [eq,a,b]
  · simp [extColors_inside _ a,extColors_outside _ b,a,b]
  · simp [extColors_outside _ a,extColors_inside _ b,a,b]
  · exact (e.property.elim a b).elim

theorem left_right_ne {V : Set Site} (e f : Edge V) : left e≠right f := by
  intro eq
  have v := congrArg Subtype.val eq
  change Sum.inl (triAt e.val)=Sum.inr f.val.1 at v
  cases v

theorem halfgraph_noParallel (V : Set Site) : (graph V).NoParallel := by
  intro e f x y l r
  rcases l with ⟨le,re⟩|⟨le,re⟩ <;> rcases r with ⟨lf,rf⟩|⟨lf,rf⟩
  · have l := congrArg Subtype.val (le.trans lf.symm)
    have r := congrArg Subtype.val (re.trans rf.symm)
    change Sum.inl (triAt e.val)=Sum.inl (triAt f.val) at l
    change Sum.inr e.val.1=Sum.inr f.val.1 at r
    exact Subtype.ext (inj_tri_dir (Sum.inl.inj l) (congrArg Prod.snd (Sum.inr.inj r)))
  · exact (left_right_ne e f (le.trans rf.symm)).elim
  · exact (left_right_ne e f (le.trans rf.symm)).elim
  · have l := congrArg Subtype.val (le.trans lf.symm)
    have r := congrArg Subtype.val (re.trans rf.symm)
    change Sum.inl (triAt e.val)=Sum.inl (triAt f.val) at l
    change Sum.inr e.val.1=Sum.inr f.val.1 at r
    exact Subtype.ext (inj_tri_dir (Sum.inl.inj l) (congrArg Prod.snd (Sum.inr.inj r)))

theorem exposed_connected {V : Set Site} [Finite V] (dom : Domain V)
    {x y : Vertex V} (hx : MeetsBoundary x) (hy : MeetsBoundary y) :
    ((graph V).selected (exposedBits V).val).Reachable x y := by
  let ξ := exposedBits V
  let η := (graph V).componentLoop ξ x
  let χ := (colorEvenEquiv dom).symm η
  have bits (e : Edge V) : colorDiff χ e=η.val e :=
    congrArg (fun w : LoopFibre (graph V) 0 => w.val e) ((colorEvenEquiv dom).apply_symm_apply η)
  have constant (p q : Site) (hp : p∈V) (hq : q∈V) (h : adjacent p q) :
      extColors χ q-extColors χ p=0 := by
    obtain ⟨m,hm|hm⟩ := adjacent_faces h
    · let e : Edge V := half (Or.inl (hm.1.symm ▸ hp)) false
      have inside := exposedBits_interior (e := e) (hm.1.symm ▸ hp) (hm.2.symm ▸ hq)
      have val := bits e
      change colorDiff χ e = (graph V).componentBits ξ.val x e at val
      rw [HalfGraph.componentBits,show ξ.val e=0 from inside,ite_self,colorDiff] at val
      rw [show (e.val.1)=m from rfl,hm.1,hm.2] at val
      rw [bit_sub_eq_add,add_comm]
      exact val
    · let e : Edge V := half (Or.inl (hm.1.symm ▸ hq)) false
      have inside := exposedBits_interior (e := e) (hm.1.symm ▸ hq) (hm.2.symm ▸ hp)
      have val := bits e
      change colorDiff χ e = (graph V).componentBits ξ.val x e at val
      rw [HalfGraph.componentBits,show ξ.val e=0 from inside,ite_self,colorDiff] at val
      rw [show (e.val.1)=m from rfl,hm.1,hm.2] at val
      rw [bit_sub_eq_add]
      exact val
  have const' (p : V) : χ p=extColors χ 0 := by
    have eq := eq_of_walk (dom.2.2.1 p.val p.property) (fun u hu v hv e => constant u v hu hv e)
    rwa [extColors_inside _ p.property] at eq
  have one : extColors χ 0=1 := by
    rcases HalfGraph.bit_cases (extColors χ 0) with zero|one
    · obtain ⟨e,inc,on⟩ := hx
      have reach := ((graph V).reach_left_iff_of_incident inc on).mpr SimpleGraph.Reachable.rfl
      have hχ : χ=(fun _ => 0) := funext (fun p => (const' p).trans zero)
      have val := bits e
      rw [hχ,colorDiff] at val
      have zeroExt (p : Site) : extColors (fun _ : V => (0:ZMod 2)) p=0 := by unfold extColors; simp
      simp only [zeroExt,add_zero] at val
      change 0 = (graph V).componentBits ξ.val x e at val
      rw [HalfGraph.componentBits,ite_eq_left reach,on] at val
      exact (zero_ne_one val).elim
    · exact one
  have whole : χ=(fun _ => 1) := funext (fun p => (const' p).trans one)
  obtain ⟨e,inc,on⟩ := hy
  have eq := bits e
  rw [whole] at eq
  change ξ.val e = (graph V).componentBits ξ.val x e at eq
  have reached : ((graph V).selected ξ.val).Reachable x ((graph V).left e) := by
    by_contra off
    rw [HalfGraph.componentBits,ite_eq_right off,on] at eq
    exact one_ne_zero eq
  exact ((graph V).reach_left_iff_of_incident inc on).mp reached

theorem neighbor_nonempty_iff_meets {V : Set Site} [Finite V] (x : Vertex V) :
    (((graph V).selected (exposedBits V).val).neighborSet x).Nonempty ↔ MeetsBoundary x := by
  constructor
  · rintro ⟨y,e,link,on⟩
    exact ⟨e,((graph V).joins_incident link).1,on⟩
  · rintro ⟨e,inc,on⟩
    exact ⟨_,e,(graph V).joins_other inc,on⟩

/-- All exposed physical sides lie on a single simple graph cycle. -/
theorem exposed_cycle {V : Set Site} [Finite V] (dom : Domain V) {root : Vertex V}
    (hx : MeetsBoundary root) :
    ∃ (p : ((graph V).selected (exposedBits V).val).Walk root root),
      p.IsCycle ∧ ∀ x : Vertex V, x∈p.support ↔ MeetsBoundary x := by
  let G := (graph V).selected (exposedBits V).val
  have hc : G.IsCycles := (graph V).even_isCycles (halfgraph_noParallel V) host_trivalent (exposedBits V)
  let c := G.connectedComponentMk root
  have rootMem : root∈c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff c root).mpr rfl
  obtain ⟨p,hp,hs⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp rootMem
    ((neighbor_nonempty_iff_meets root).mpr hx)
  refine ⟨p,hp,fun x => ?_⟩
  constructor
  · intro hm
    exact (neighbor_nonempty_iff_meets x).mp (G.mem_support_of_mem_walk_support p hp.not_nil hm)
  · intro h
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph,hs,SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr (exposed_connected dom hx h)).symm

#print axioms halfgraph_noParallel
#print axioms exposed_connected
#print axioms exposed_cycle

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
