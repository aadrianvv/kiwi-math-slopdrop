import KiwiLean.P25a.SupportedGluing

/-! Gluing unordered data in the presence of guards. A merge rule travels
with the two child guards and the cut. The parent guard need not be disjoint
from either part of the data. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
open scoped Pointwise
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {G : GroupOn α} {X : Set α}
  {F E D U V W : Finset α} {g : Equiv.Perm α}

def Transport (G : GroupOn α) (F V W : Finset α) :=
  ∃ g ∈ residual (guard G F), g • V = W

theorem Transport.refl (G : GroupOn α) (F V : Finset α) : Transport G F V V :=
  ⟨1,Subgroup.one_mem _,one_smul _ _⟩

theorem Transport.symm (h : Transport G F V W) : Transport G F W V := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g⁻¹,Subgroup.inv_mem _ hg,inv_smul_smul ..⟩

theorem Transport.trans (h : Transport G F U V) (k : Transport G F V W) : Transport G F U W := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨f,hf,rfl⟩ := k
  exact ⟨f*g,Subgroup.mul_mem _ hf hg,mul_smul ..⟩

theorem guard_conj (hg : g ∈ G) {f : Equiv.Perm α} (hf : f ∈ guard G F) :
    g*f*g⁻¹ ∈ guard G (g • F) := by
  refine ⟨G.mul_mem (G.mul_mem hg hf.1) (G.inv_mem hg),?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_smul_finset.mp hx
  simp [Equiv.Perm.smul_def,hf.2 a ha]

theorem Transport.conj (h : Transport G F V W) (cl : Closed G) (hg : g ∈ G) :
    Transport G (g • F) (g • V) (g • W) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨_,residual_conj (cl.fix _) g (fun _ k => guard_conj hg k) hf,?_⟩
  rw [mul_smul,inv_smul_smul,mul_smul]

theorem Stable.conj (s : Stable (guard G F) X) (hg : g ∈ G) :
    Stable (guard G (g • F)) (g • X) := by
  intro f hf x hx
  obtain ⟨a,ha,rfl⟩ := Set.mem_smul_set.mp hx
  have hc := guard_conj (G.inv_mem hg) hf
  rw [inv_smul_smul,inv_inv] at hc
  refine Set.mem_smul_set.mpr ⟨_,s _ hc a ha,?_⟩
  simp [Equiv.Perm.smul_def]

theorem move_inside (h : (↑V : Set α) ⊆ X) (g : Equiv.Perm α) :
    (↑(g • V) : Set α) ⊆ g • X := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_smul_finset.mp hx
  exact Set.mem_smul_set.mpr ⟨a,h ha,rfl⟩

def Merge (G : GroupOn α) (F E D : Finset α) (X : Set α) : Prop :=
  ∀ {V V' W W' : Finset α}, (↑V : Set α) ⊆ X → (↑V' : Set α) ⊆ X →
    (↑W : Set α) ⊆ Xᶜ → (↑W' : Set α) ⊆ Xᶜ →
    Transport G E V V' → Transport G D W W' → Transport G F (V ∪ W) (V' ∪ W')

theorem Merge.conj (h : Merge G F E D X) (cl : Closed G) (hg : g ∈ G) :
    Merge G (g • F) (g • E) (g • D) (g • X) := by
  intro V V' W W' v v' w w' a b
  have hh {Y : Set α} {T : Finset α} (ht : (↑T : Set α) ⊆ g • Y) :
      (↑(g⁻¹ • T) : Set α) ⊆ Y := by
    simpa only [inv_smul_smul] using move_inside ht g⁻¹
  rw [← Set.smul_set_compl] at w w'
  have l := a.conj cl (G.inv_mem hg)
  have r := b.conj cl (G.inv_mem hg)
  rw [inv_smul_smul] at l r
  have m := (h (hh v) (hh v') (hh w) (hh w') l r).conj cl hg
  simpa only [smul_finset_union,smul_inv_smul] using m

/-- A child can move its tuple by the parent's residual while fixing
the other side pointwise. -/
def Independent (G : GroupOn α) (F E : Finset α) (X : Set α) : Prop :=
  ∀ (V : Finset α) (g : Equiv.Perm α), g ∈ residual (guard G E) →
    (∀ a ∈ V, a ∈ X) → (∀ a ∈ V, g a ∈ X) →
    ∃ f ∈ residual (guard G F), (∀ a ∈ V, f a = g a) ∧ ∀ a ∉ X, f a = a

theorem Independent.unordered (h : Independent G F E X)
    (v : (↑V : Set α) ⊆ X) (w : (↑W : Set α) ⊆ X) (m : Transport G E V W) :
    ∃ g ∈ residual (guard G F), g • V = W ∧ ∀ a ∉ X, g a = a := by
  obtain ⟨g,hg,rfl⟩ := m
  obtain ⟨f,hf,d,fix⟩ := h V g hg (fun _ ha => v ha)
    (fun a ha => w (mem_smul_finset.mpr ⟨a,ha,rfl⟩))
  exact ⟨f,hf,by rw [smul_finset_def,smul_finset_def]; exact Finset.image_congr d,fix⟩

theorem Independent.merge (l : Independent G F E X) (r : Independent G F D Xᶜ) :
    Merge G F E D X := by
  intro V V' W W' v v' w w' a b
  obtain ⟨g,hg,e,fixg⟩ := l.unordered v v' a
  obtain ⟨f,hf,d,fixf⟩ := r.unordered w w' b
  have eq {T : Finset α} {g : Equiv.Perm α} (h : ∀ a ∈ T, g a = a) : g • T = T := by
    rw [smul_finset_def]
    exact (Finset.image_congr (g := id) h).trans image_id
  have l' : g • W = W := eq (fun a ha => fixg a (w ha))
  have r' : f • V' = V' := eq (fun a ha => fixf a (not_not.mpr (v' ha)))
  exact ⟨f*g,Subgroup.mul_mem _ hf hg,by rw [mul_smul,smul_finset_union,e,l',
    smul_finset_union,r',d]⟩

omit [DecidableEq α] in
theorem Independent.of_tuple (cl : Closed G) (keep : ∀ a ∈ F, a ∈ X → a ∈ E)
    (h : ∀ (T : Finset α) (x y : T → X), Moves (residual (guard G E)) x y →
      Moves (residual (support (guard G E) X)) x y) : Independent G F E X := by
  intro V g hg hv hw
  let x (i : V) : X := ⟨i,hv i i.property⟩
  let y (i : V) : X := ⟨g i,hw i i.property⟩
  obtain ⟨f,hf,d⟩ := h V x y ⟨g,hg,fun _ => rfl⟩
  exact ⟨f,supported_le_guard cl keep hf,fun i hi => d ⟨i,hi⟩,
    (residual_le ((cl.fix _).fix _) hf).2⟩

omit [DecidableEq α] in
theorem Supported.independent [Countable α] (h : Supported G X) (cl : Closed G)
    (s : Stable (guard G E) X) (keep : ∀ a ∈ F, a ∈ X → a ∈ E) :
    Independent G F E X :=
  Independent.of_tuple cl keep (fun _ _ _ => h.glue cl s)

#print axioms Supported.independent
#print axioms Independent.merge
#print axioms Merge.conj
end KiwiLean.P25a
