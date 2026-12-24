import KiwiLean.P25a.GuardedRegions

/-! R407. Uniform finite row bounds across all terminal cuts. A mask
splits a tuple into the part inside a region and the part outside it.
The inside code is chosen before the exterior values. Invariance under
the original group suffices for atomic relations. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
open scoped Pointwise
set_option autoImplicit false

universe u
variable {α : Type u} {G : GroupOn α} {k : ℕ} {σ τ : Type}

def joinAt (s : σ → Bool) (x y : σ → α) (i : σ) := if s i then x i else y i

def InPart (X : Set α) (s : σ → Bool) (x : σ → α) := ∀ i, s i = true → x i ∈ X

def OutPart (X : Set α) (s : σ → Bool) (y : σ → α) := ∀ i, s i = false → y i ∉ X

def Guarded (G : GroupOn α) (k : ℕ) (X : Set α) :=
  ∃ F : Finset α, F.card ≤ k ∧ Region G F X

def Rectangular (G : GroupOn α) (k : ℕ) (R : (σ → α) → Prop) : Prop :=
  ∀ s : σ → Bool, ∃ (γ : Type u) (_ : Finite γ), ∀ X, Guarded G k X →
    ∃ c : (σ → α) → γ, ∀ x x' y, InPart X s x → InPart X s x' → OutPart X s y →
      c x = c x' → (R (joinAt s x y) ↔ R (joinAt s x' y))

namespace Rectangular
variable {R S : (σ → α) → Prop}

theorem congr (r : Rectangular G k R) (eq : ∀ x, R x ↔ S x) :
    Rectangular G k S := (funext fun x => propext (eq x)) ▸ r

theorem bool (r : Rectangular G k R) (t : Rectangular G k S) (f : Prop → Prop → Prop) :
    Rectangular G k (fun x => f (R x) (S x)) := by
  intro s
  obtain ⟨A,_,ca⟩ := r s
  obtain ⟨B,_,cb⟩ := t s
  refine ⟨A × B,inferInstance,fun X h => ?_⟩
  obtain ⟨a,ok⟩ := ca X h
  obtain ⟨b,good⟩ := cb X h
  refine ⟨fun x => (a x,b x),fun x x' y u v w e => ?_⟩
  dsimp only
  rw [propext (ok x x' y u v w (Prod.mk.inj e).1),
    propext (good x x' y u v w (Prod.mk.inj e).2)]

theorem pull (r : Rectangular G k R) (e : σ → τ) :
    Rectangular G k (fun x : τ → α => R (x ∘ e)) := by
  intro s
  obtain ⟨A,_,ca⟩ := r (s ∘ e)
  refine ⟨A,inferInstance,fun X h => ?_⟩
  obtain ⟨a,ok⟩ := ca X h
  exact ⟨fun x => a (x ∘ e),fun x x' y u v w eq =>
    ok (x ∘ e) (x' ∘ e) (y ∘ e) (fun i => u (e i)) (fun i => v (e i))
      (fun i => w (e i)) eq⟩

theorem unary (i : σ) (P : α → Prop) : Rectangular G k (fun x => P (x i)) := by
  intro s
  refine ⟨ULift.{u} Prop,inferInstance,fun X _ =>
    ⟨fun x => ⟨P (x i)⟩,fun x x' y _ _ _ e => ?_⟩⟩
  by_cases b : s i = true
  · simp only [joinAt,b,↓reduceIte]
    exact Iff.of_eq (congrArg ULift.down e)
  · simp [joinAt,b]

theorem invariant [Infinite α] [Countable α] [Fintype σ]
    (o : Oligo G Set.univ) (cl : Closed G) (inv : ∀ g ∈ G, ∀ x, R (g ∘ x) ↔ R x) :
    Rectangular G k R := by
  classical
  intro s
  obtain ⟨U,hu⟩ := o.normalize k
  let H := residual (guard G U)
  let Q := Quotient (orbit H Set.univ σ)
  have fq : Finite Q := ((o.guard U (by simp)).residual (cl.fix _) (by simp)).finite _
  refine ⟨Q,fq,fun X h => ?_⟩
  obtain ⟨F,hf,reg⟩ := h
  obtain ⟨g,hg,sub⟩ := hu F hf
  let a (x : σ → α) (i : σ) : (Set.univ : Set α) := ⟨g (x i),Set.mem_univ _⟩
  refine ⟨fun x => Quotient.mk _ (a x),fun x x' y u v w eq => ?_⟩
  obtain ⟨f,fh,m⟩ := Quotient.exact eq
  have move (i) : (g⁻¹*f*g) (x i) = x' i := g.symm_apply_eq.mpr (m i)
  have hres : g⁻¹*f*g ∈ residual (guard G F) := by
    have subgrp : ∀ q ∈ guard G U, g⁻¹*q*(g⁻¹)⁻¹ ∈ guard G F := by
      intro q hq
      rw [inv_inv]
      refine ⟨G.mul_mem (G.mul_mem (G.inv_mem hg) hq.1) hg,?_⟩
      intro t ht
      exact g.symm_apply_eq.mpr (hq.2 _ (sub (mem_smul_finset.mpr ⟨t,ht,rfl⟩)))
    simpa only [inv_inv] using residual_conj (cl.fix _) g⁻¹ subgrp fh
  let V := (univ.filter fun i => s i = true).image x
  let W := (univ.filter fun i => s i = false).image y
  have inV (z) (hz : z ∈ V) : z ∈ X ∧ (g⁻¹*f*g) z ∈ X := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [move]
    exact ⟨u i (mem_filter.mp hi).2,v i (mem_filter.mp hi).2⟩
  have outW (z) (hz : z ∈ W) : z ∉ X := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact w i (mem_filter.mp hi).2
  obtain ⟨r,hr,d,fix⟩ := reg V W _ hres (fun _ hz => (inV _ hz).1)
    (fun _ hz => (inV _ hz).2) outW
  have act : r ∘ joinAt s x y = joinAt s x' y := by
    ext i
    by_cases b : s i = true
    · simp only [Function.comp_apply,joinAt,b,↓reduceIte]
      exact (d _ (mem_image_of_mem x (mem_filter.mpr ⟨mem_univ _,b⟩))).trans (move i)
    simp only [Function.comp_apply,joinAt,ite_eq_right b]
    exact fix _ (mem_image_of_mem y (mem_filter.mpr ⟨mem_univ _,Bool.eq_false_iff.mpr b⟩))
  exact (inv r hr _).symm.trans (Iff.of_eq (congrArg R act))

#print axioms invariant
end Rectangular
end KiwiLean.P25a
