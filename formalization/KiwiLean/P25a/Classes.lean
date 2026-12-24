import KiwiLean.P25a.Residual

/-! Each finite invariant partition of tuples is preserved class by class
by the residual. Partitions can be defined just on an invariant part. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α ι : Type*} {G H : GroupOn α} {X : Set α} {r : Setoid (ι → X)}

def Stable (G : GroupOn α) (X : Set α) := ∀ g ∈ G, ∀ a ∈ X, g a ∈ X

theorem Stable.iff (h : Stable G X) {g : Equiv.Perm α} (hg : g ∈ G) (a : α) :
    g a ∈ X ↔ a ∈ X := by
  refine ⟨fun ha => ?_,h _ hg a⟩
  simpa using h g⁻¹ (G.inv_mem hg) _ ha

theorem Stable.compl (h : Stable G X) : Stable G Xᶜ :=
  fun _ hg a => (h.iff hg a).not.mpr

theorem Stable.sub (h : Stable G X) (sub : H ≤ G) : Stable H X :=
  fun _ hg => h _ (sub hg)

def Stable.push (h : Stable G X) (g : G) (x : ι → X) : ι → X :=
  fun i => ⟨g.val (x i),h g.val g.property _ (x i).property⟩

theorem Stable.push_mul (h : Stable G X) (g f : G) (x : ι → X) :
    h.push (g*f) x = h.push g (h.push f x) := rfl

theorem Stable.cancel (h : Stable G X) (g : G) (x : ι → X) :
    h.push g (h.push g⁻¹ x) = x := by
  rw [← h.push_mul,mul_inv_cancel]
  rfl

theorem Invariant.push (inv : Invariant G X r) (s : Stable G X) (g : G)
    {x y : ι → X} (m : r.r x y) : r.r (s.push g x) (s.push g y) := by
  apply (inv x y _ _ ?_).mp m
  exact ⟨g,g.property,fun i => by cases i <;> rfl⟩

def kernel (s : Stable G X) (r : Setoid (ι → X)) : GroupOn α where
  carrier := {g | ∃ hg : g ∈ G, ∀ x, r.r x (s.push ⟨g,hg⟩ x)}
  one_mem' := ⟨G.one_mem,fun x => r.refl x⟩
  mul_mem' := by
    rintro g f ⟨hg,e⟩ ⟨hf,d⟩
    exact ⟨G.mul_mem hg hf,fun x => r.trans (d x) (e _)⟩
  inv_mem' := by
    rintro g ⟨hg,e⟩
    refine ⟨G.inv_mem hg,fun x => ?_⟩
    have d := r.symm (e (s.push (⟨g,hg⟩ : G)⁻¹ x))
    rw [s.cancel] at d
    exact d

theorem kernel_stage [Finite ι] (cl : Closed G) (s : Stable G X)
    (inv : Invariant G X r) (fin : Finite (Quotient r)) : Stage G (kernel s r) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  have sub : kernel s r ≤ G := fun _ h => h.choose
  refine ⟨sub,?_,?_,?_⟩
  · apply le_antisymm _ (le_finiteAgreementClosure _)
    intro g hg
    have hG : g ∈ G := by
      rw [← cl]
      intro F
      obtain ⟨f,hf,e⟩ := hg F
      exact ⟨f,sub hf,e⟩
    refine ⟨hG,fun x => ?_⟩
    obtain ⟨f,⟨hf,d⟩,e⟩ := hg (univ.image (fun i => (x i).val))
    have same : s.push ⟨f,hf⟩ x = s.push ⟨g,hG⟩ x := by
      funext i
      exact Subtype.ext (e _ (mem_image_of_mem (fun j => (x j).val) (mem_univ i)))
    rw [← same]
    exact d _
  · rintro g hg f ⟨hf,d⟩
    refine ⟨G.mul_mem (G.mul_mem hg hf) (G.inv_mem hg),fun x => ?_⟩
    have k := inv.push s ⟨g,hg⟩ (d (s.push (⟨g,hg⟩ : G)⁻¹ x))
    rw [s.cancel] at k
    exact k
  · let code (g : G) (q : Quotient r) := Quotient.mk r (s.push g q.out)
    apply few_of_code code
    intro g f he
    have comp (y : ι → X) : r.r (s.push f y) (s.push g y) := by
      have m := Quotient.mk_out (s := r) y
      have d : r.r (s.push f (Quotient.mk r y).out) (s.push g (Quotient.mk r y).out) :=
        Quotient.exact (congrFun he.symm (Quotient.mk r y))
      exact r.trans (r.symm (inv.push s f m)) (r.trans d (inv.push s g m))
    refine ⟨G.mul_mem g.property (G.inv_mem f.property),fun x => ?_⟩
    have k := comp (s.push f⁻¹ x)
    rw [s.cancel] at k
    exact k

theorem Invariant.residual [Finite ι] (inv : Invariant G X r) (cl : Closed G)
    (s : Stable G X) (fin : Finite (Quotient r)) {x y : ι → X}
    (m : Moves (residual G) x y) : r.r x y := by
  obtain ⟨g,hg,e⟩ := m
  obtain ⟨hG,d⟩ := (show g ∈ kernel s r from Subgroup.mem_sInf.mp hg _ (kernel_stage cl s inv fin))
  have same : s.push ⟨g,hG⟩ x = y := funext (fun i => Subtype.ext (e i))
  rw [← same]
  exact d _

#print axioms Invariant.residual
end KiwiLean.P25a
