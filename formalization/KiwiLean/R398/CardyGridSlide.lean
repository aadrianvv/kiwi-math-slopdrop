import KiwiLean.R398.CardyCoreCorrection

/-!
# Moving a grid circulation along an exterior walk

Consider the horizontal and vertical increments of a triangular grid.
An edge with an exterior endpoint is free to change. Its increment can
move any prescribed defect between the two adjacent parallelograms.
A diagonal exterior step is routed via their common neighbor.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def east : Site := (1,0)
def north : Site := (0,1)

def curl (h v : Site → ℂ) (x : Site) := h x + v (x+east) - v x - h (x+north)

def free (V : Set Site) (h v : Site → ℂ) : Prop :=
  (∀ x ∈ V, x+east ∈ V → h x = 0) ∧ (∀ x ∈ V, x+north ∈ V → v x = 0)

def dotAt (p : Site) (a : ℂ) (x : Site) := if x=p then a else 0

def Slide (V : Set Site) (p q : Site) : Prop :=
  ∀ a : ℂ, ∃ h v, free V h v ∧ ∀ x, curl h v x = dotAt p a x - dotAt q a x

variable {V : Set Site} {p q r : Site}

theorem Slide.refl (V : Set Site) (p : Site) : Slide V p p := by
  intro a
  refine ⟨0,0,by simp [free],?_⟩
  intro x
  simp [curl]

theorem Slide.symm (s : Slide V p q) : Slide V q p := by
  intro a
  obtain ⟨h,v,f,eq⟩ := s a
  refine ⟨-h,-v,⟨fun x hx he => by simp [f.1 x hx he],
    fun x hx hn => by simp [f.2 x hx hn]⟩,?_⟩
  intro x
  rw [← neg_sub,← eq]
  simp only [curl,Pi.neg_apply]
  ring

theorem Slide.trans (s : Slide V p q) (t : Slide V q r) : Slide V p r := by
  intro a
  obtain ⟨h,v,f,eq⟩ := s a
  obtain ⟨i,w,g,id⟩ := t a
  refine ⟨h+i,v+w,⟨fun x hx he => by simp [f.1 x hx he,g.1 x hx he],
    fun x hx hn => by simp [f.2 x hx hn,g.2 x hx hn]⟩,?_⟩
  intro x
  have add : curl (h+i) (v+w) x = curl h v x + curl i w x := by
    simp only [curl,Pi.add_apply];ring
  rw [add,eq,id];ring

theorem Slide.right (off : p+east ∉ V ∨ p+east+north ∉ V) : Slide V p (p+east) := by
  intro a
  refine ⟨0,dotAt (p+east) a,⟨fun _ _ _ => rfl,?_⟩,?_⟩
  · intro x hx hn
    exact ite_eq_right (by rintro rfl;exact off.elim (fun h => h hx) (fun h => h hn))
  intro x
  simp [curl,dotAt]

theorem Slide.up (off : p+north ∉ V ∨ p+north+east ∉ V) : Slide V p (p+north) := by
  intro a
  refine ⟨-dotAt (p+north) a,0,⟨?_,fun _ _ _ => rfl⟩,?_⟩
  · intro x hx he
    have ne : x ≠ p+north := by rintro rfl;exact off.elim (fun h => h hx) (fun h => h he)
    simp [dotAt,ne]
  intro x
  simp only [curl,dotAt,Pi.neg_apply,Pi.zero_apply,add_right_cancel_iff]
  ring

theorem Slide.diagonal (hp : p ∉ V) (hq : q ∉ V) (eq : p+east = q+north) :
    Slide V p q := by
  let r := p-north
  have rn : r+north = p := sub_add_cancel _ _
  have re : r+east = q := by
    apply add_right_cancel (b := north)
    rwa [add_right_comm,rn]
  have first : Slide V r (r+north) := Slide.up (Or.inl (rn ▸ hp))
  have second : Slide V r (r+east) := Slide.right (Or.inl (re ▸ hq))
  rw [rn] at first
  rw [re] at second
  exact first.symm.trans second

theorem Slide.step (hp : p ∉ V) (hq : q ∉ V) (adj : adjacent p q) : Slide V p q := by
  have cases : q = p+east ∨ p = q+east ∨ q = p+north ∨ p = q+north ∨
      p+east = q+north ∨ q+east = p+north := by
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,east,north]
    simp only [adjacent,abs_eq (by norm_num : (0:ℤ) ≤ 1)] at adj
    omega
  rcases cases with rfl|rfl|rfl|rfl|d|d
  · exact Slide.right (Or.inl hq)
  · exact (Slide.right (Or.inl hp)).symm
  · exact Slide.up (Or.inl hq)
  · exact (Slide.up (Or.inl hp)).symm
  · exact Slide.diagonal hp hq d
  · exact (Slide.diagonal hq hp d).symm

theorem Slide.walk (path : Walk Vᶜ p q) : Slide V p q := by
  obtain ⟨start,walk⟩ := path
  induction walk with
  | refl => exact Slide.refl _ _
  | @tail x y prev edge ih =>
    exact ih.trans (Slide.step (show Walk Vᶜ p x from ⟨start,prev⟩).target_mem edge.2 edge.1)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
