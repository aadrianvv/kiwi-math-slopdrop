import KiwiLean.P25b.PathCompose

/-! R408 §§2–3. Strong colours and coordinate changes at the ends of
an interval. A unit fixes the guard pointwise and preserves the state
domain, without any restriction on its order as a permutation. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
open scoped Pointwise
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {S T : Set α} {O : Finset (Set α)}
    {F E D : Finset α} {e d : α → α} {p q : Equiv.Perm α}

def units (G : GroupOn α) (F : Finset α) (S : Set α) : GroupOn α where
  carrier := {g | g ∈ guard G F ∧ ∀ z, g z ∈ S ↔ z ∈ S}
  one_mem' := ⟨Subgroup.one_mem _,fun _ => Iff.rfl⟩
  mul_mem' := fun {f g} a b => ⟨Subgroup.mul_mem _ a.1 b.1,
    fun z => (a.2 _).trans (b.2 z)⟩
  inv_mem' := fun {f} a => ⟨Subgroup.inv_mem _ a.1,
    fun z => (a.2 (f.symm z)).symm.trans (by simp)⟩

theorem unit_maps {g : Equiv.Perm α} (h : g ∈ units G F S) : Set.MapsTo g S S :=
  fun _ hz => (h.2 _).mpr hz

theorem change_unit (hg : p ∈ G) (hh : q ∈ G)
    (names : ∀ z ∈ F, p z = q z) (dom : p '' S = q '' S) :
    p⁻¹*q ∈ units G F S := by
  refine ⟨⟨G.mul_mem (G.inv_mem hg) hh,fun z hz => p.symm_apply_eq.mpr (names z hz).symm⟩,?_⟩
  intro z
  constructor
  · intro h
    have mem : q z ∈ p '' S := ⟨_,h,p.apply_symm_apply _⟩
    rw [dom] at mem
    obtain ⟨t,ht,eq⟩ := mem
    exact (q.injective eq) ▸ ht
  intro hz
  have mem : q z ∈ p '' S := dom.symm ▸ Set.mem_image_of_mem _ hz
  obtain ⟨t,ht,eq⟩ := mem
  exact (p.symm_apply_eq.mpr eq.symm).symm ▸ ht

theorem strong_conjugate [DecidableEq α] (cl : Closed G) (hp : p ∈ G)
    {g : Equiv.Perm α} (hg : g ∈ strong G E) : p*g*p⁻¹ ∈ strong G (p • E) :=
  residual_conj (cl.fix _) p (fun _ h => guard_conj hp h) hg

theorem strong_stable [DecidableEq α] (cl : Closed G) (hp : p ∈ G)
    (s : Stable (strong G E) S) : Stable (strong G (p • E)) (p '' S) := by
  rintro h hh _ ⟨z,hz,rfl⟩
  have m := strong_conjugate cl (G.inv_mem hp) hh
  rw [inv_smul_smul,inv_inv] at m
  exact ⟨_,s _ m z hz,p.apply_symm_apply _⟩

theorem strong_mono (cl : Closed G) (sub : E ⊆ D) : strong G D ≤ strong G E :=
  residual_mono (cl.fix _) (fun _ h => ⟨h.1,fun t ht => h.2 t (sub ht)⟩)

theorem lift_unit [DecidableEq α] (cl : Closed G) (hp : p ∈ G) :
    Lifts (strong G E) (strong G (p • E)) S p := by
  intro V _ g hg _
  refine ⟨_,strong_conjugate cl hp hg,?_⟩
  intro z _
  change p (g (p.symm (p z))) = _
  rw [p.symm_apply_apply]

theorem Transit.rebase [DecidableEq α] (t : Transit G F E S d) (laws : RowLaws G)
    (cl : Closed G) (hp : p ∈ G) (hq : q ∈ G) :
    Transit G (p • F) (q • E) (q '' S) (p ∘ d ∘ q.symm) := by
  classical
  have pull : Set.MapsTo q.symm (q '' S) S := by
    rintro z ⟨a,ha,rfl⟩
    rwa [q.symm_apply_apply]
  have low := lift_unit (E := q • E) (S := q '' S) cl (G.inv_mem hq)
  rw [inv_smul_smul] at low
  refine ⟨strong_stable cl hq t.stable,
    (low.comp t.lift pull).comp (lift_unit cl hp) (Set.mapsTo_univ _ _),?_⟩
  obtain ⟨g,O,r⟩ := t.record
  let u : G := ⟨q,hq⟩
  let P := O.image (fun X => q '' X)
  refine ⟨p*g*q⁻¹,P,⟨G.mul_mem (G.mul_mem hp r.mem) (G.inv_mem hq),r.pack.move laws u,?_,?_,?_⟩⟩
  · intro z hz Y hy
    obtain ⟨a,ha,rfl⟩ := mem_smul_finset.mp hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    rintro ⟨b,hb,eq⟩
    exact r.clear ha _ hx (q.injective eq ▸ hb)
  · intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,m⟩ := r.meet _ hx
    refine ⟨q a,Set.mem_image_of_mem _ ha,mem_smul_finset.mpr ⟨g a,m,?_⟩⟩
    change p (g a) = p (g (q.symm (q a)))
    rw [q.symm_apply_apply]
  have dom : Set.MapsTo q.symm ((q '' S) ∩ ClearOf P) (S ∩ ClearOf O) := by
    intro z hz
    refine ⟨pull hz.1,?_⟩
    intro X hx k
    exact hz.2 _ (mem_image_of_mem (fun Y => q '' Y) hx) ⟨_,k,q.apply_symm_apply _⟩
  exact (lift_unit cl hp).map (r.agree.input dom) (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _)

#print axioms Transit.rebase
end KiwiLean.P25b
