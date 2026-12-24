import KiwiLean.P25b.NodeFiniteness

/-! R408 §§2–4. A chart identifies an actual guarded domain with
one of finitely many states. It transports both residuals and lifted
actions, including fixed sets on sibling branches. -/

noncomputable section
namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
open scoped Pointwise
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {G H : GroupOn α}
    {F E D V U W : Finset α} {e f : α → α} {S T X : Set α}

structure Chart (P : Base α) (F V : Finset α) where
  state : State P
  g : Equiv.Perm α
  mem : g ∈ P.G
  names : state.F = g • F
  domain : state.S = g '' Scope P.G F V

namespace Chart

theorem exists_chart (p : Equiv.Perm α) (hp : p ∈ P.G) (small : p • F ⊆ P.pool)
    (V : Finset α) : Nonempty (Chart P F V) := by
  have inside : (↑(p • F) : Set α) ⊆ p '' Scope P.G F V := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_smul_finset.mp hz
    exact ⟨x,Scope.base (.inl hx),rfl⟩
  let A : State P := ⟨_,_,small,inside,strong_stable P.cl hp Scope.stable⟩
  exact ⟨A,p,hp,rfl,rfl⟩

variable (a : Chart P E U) (b : Chart P D W) (c : Chart P F V)

theorem push : Set.MapsTo a.g (Scope P.G E U) a.state.S := by
  rw [a.domain]
  exact Set.mapsTo_image _ _

theorem pull : Set.MapsTo a.g.symm a.state.S (Scope P.G E U) := by
  rw [a.domain]
  rintro z ⟨y,hy,rfl⟩
  rwa [a.g.symm_apply_apply]

theorem point {z : α} (hz : z ∈ U) : a.g z ∈ a.state.S := a.push (Scope.base (.inr hz))

theorem forwards {p : Equiv.Perm α} (hp : p ∈ strong P.G E) :
    a.g*p*a.g⁻¹ ∈ a.state.H := by
  rw [State.H,a.names]
  exact strong_conjugate P.cl a.mem hp

theorem backwards {p : Equiv.Perm α} (hp : p ∈ a.state.H) :
    a.g⁻¹*p*a.g ∈ strong P.G E := by
  have l := strong_conjugate P.cl (P.G.inv_mem a.mem) hp
  rwa [a.names,inv_smul_smul,inv_inv] at l

def adjust (a : Chart P E U) (u : Gauges P) : Chart P E U where
  state := a.state
  g := (u a.state).val⁻¹ * a.g
  mem := P.G.mul_mem (P.G.inv_mem (u a.state).property.1.1) a.mem
  names := by
    rw [mul_smul,← a.names]
    have h := (Subgroup.inv_mem _ (u a.state).property).1.2
    rw [smul_finset_def]
    exact ((image_congr (g := id) h).trans image_id).symm
  domain := by
    let h := (u a.state).property
    rw [show ⇑((u a.state).val⁻¹ * a.g) = (u a.state).val.symm ∘ a.g from rfl,Function.comp_def,
      ← Set.image_image (g := (u a.state).val.symm) (f := a.g),← a.domain]
    ext z
    constructor
    · exact fun hz => ⟨_,(h.2 z).mpr hz,(u a.state).val.symm_apply_apply _⟩
    rintro ⟨y,hy,rfl⟩
    exact unit_maps (Subgroup.inv_mem _ h) hy

/-- Raw coordinates in the two child states differ independently.
They cancel against the incoming coordinate on the previous edge. -/
def along (a : Chart P E U) (c : Chart P F V) (f : α → α) := c.g ∘ f ∘ a.g.symm

theorem into (h : Set.MapsTo f (Scope P.G E U) (Scope P.G F V)) :
    Set.MapsTo (a.along c f) a.state.S c.state.S := c.push.comp (h.comp a.pull)

theorem lift (h : Lifts (strong P.G E) (P25a.fix (strong P.G F) X) (Scope P.G E U) f) :
    Lifts a.state.H (P25a.fix c.state.H (c.g '' X)) a.state.S (a.along c f) := by
  intro T ht p hp dst
  obtain ⟨q,hq,w⟩ := h (T.image a.g.symm) (by
    intro z hz
    obtain ⟨t,tv,rfl⟩ := mem_image.mp hz
    exact a.pull (ht tv)) _ (a.backwards hp) (by
      intro z hz
      obtain ⟨t,tv,rfl⟩ := mem_image.mp hz
      change a.g.symm (p (a.g (a.g.symm t))) ∈ _
      rw [a.g.apply_symm_apply]
      exact a.pull (dst tv))
  refine ⟨_,⟨c.forwards hq.1,?_⟩,?_⟩
  · rintro z ⟨t,th,rfl⟩
    change c.g (q (c.g.symm (c.g t))) = _
    rw [c.g.symm_apply_apply,hq.2 _ th]
  intro z hz
  change c.g (q (c.g.symm (c.g (f (a.g.symm z))))) = c.g (f (a.g.symm (p z)))
  rw [c.g.symm_apply_apply,w _ (mem_image_of_mem a.g.symm hz)]
  change c.g (f (a.g.symm (p (a.g (a.g.symm z))))) = _
  rw [a.g.apply_symm_apply]

theorem sibling : (b.along c f) '' b.state.S ⊆ c.g '' (f '' Scope P.G D W) := by
  rintro z ⟨t,ht,rfl⟩
  exact ⟨_,⟨_,b.pull ht,rfl⟩,rfl⟩

def fork (a : Chart P E U) (b : Chart P D W) (c : Chart P F V)
    (op : Joint P.G F V E U D W e f) : Fork a.state b.state c.state where
  l := ⟨_,a.into c op.left,(a.lift c op.liftLeft).relax (fun _ h => h.1)⟩
  r := ⟨_,b.into c op.right,(b.lift c op.liftRight).relax (fun _ h => h.1)⟩
  left := (a.lift c op.liftLeft).relax (fun _ h => ⟨h.1,fun t ht => h.2 t (b.sibling c ht)⟩)
  right := (b.lift c op.liftRight).relax (fun _ h => ⟨h.1,fun t ht => h.2 t (a.sibling c ht)⟩)

theorem fork_twist (op : Joint P.G F V E U D W e f) (w : Bool → Gauges P) :
    (a.fork b c op).twist w = (a.adjust (w true)).fork (b.adjust (w false)) c op := by
  rfl

theorem simple (op : Joint P.G F V E U D W id f) (win : Window P.G F E U D f) :
    Simple (a.fork b c op) := by
  obtain ⟨Y,N,small,st,av,mv⟩ := win
  refine ⟨c.g*a.g⁻¹,c.g*b.g⁻¹,b.g '' Y,b.g • N,P.G.mul_mem c.mem (P.G.inv_mem a.mem),
    P.G.mul_mem c.mem (P.G.inv_mem b.mem),?_,by rwa [card_smul_finset],st.conj b.mem,?_⟩
  · intro R T rs ts
    obtain ⟨g,hg,w⟩ := mv.symm (T.image b.g.symm) (by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨u,hu,eq⟩ := (ts ht).2
      exact (b.g.symm_apply_eq.mpr eq.symm).symm ▸ hu)
    refine ⟨_,c.forwards hg.1,?_,?_⟩
    · intro z hz
      change c.g (g (c.g.symm (c.g (a.g.symm z)))) = c.g (a.g.symm z)
      rw [c.g.symm_apply_apply,hg.2 _ (a.pull (rs hz))]
    intro z hz
    change c.g (g (c.g.symm (c.g (f (b.g.symm z))))) = c.g (b.g.symm z)
    rw [c.g.symm_apply_apply,w _ (mem_image_of_mem _ hz)]
    rfl
  intro R T rs
  obtain ⟨g,hg,w⟩ := av (R.image b.g.symm) (T.image b.g.symm) (by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,eq⟩ := rs ht
    exact (b.g.symm_apply_eq.mpr eq.symm).symm ▸ hu)
  refine ⟨_,⟨b.forwards hg.1,?_⟩,?_⟩
  · intro z hz
    change b.g (g (b.g.symm z)) = z
    rw [hg.2 _ (mem_image_of_mem _ hz),b.g.apply_symm_apply]
  intro z hz
  exact ⟨_,w (mem_image_of_mem _ hz),rfl⟩

end Chart
#print axioms Chart.fork
#print axioms Chart.simple
end KiwiLean.P25b
