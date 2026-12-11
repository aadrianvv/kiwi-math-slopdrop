import KiwiLean.ClumsyPacking.AuditA4Span
import KiwiLean.ClumsyPacking.AuditA4ChargeCount

namespace KiwiLean.AuditA4
open SimpleGraph

variable {ι : Type*} {k N : ℕ} [NeZero N]
variable (C : ι → Shape k)

def localCell (x : Torus N) (a : ι×Torus N) (p : Point) : Point :=
  liftPoint (a.2-x)+p

theorem inBox_add {R S : ℤ} {u v : Point} (hu : InBox R u) (hv : InBox S v) :
    InBox (R+S) (u+v) := by
  constructor
  · change |u.1+v.1|≤R+S
    exact (abs_add_le ..).trans (add_le_add hu.1 hv.1)
  · change |u.2+v.2|≤R+S
    exact (abs_add_le ..).trans (add_le_add hu.2 hv.2)

theorem lift_anchor_bound (hN : 2*(2*((k:ℤ)-1))<(N:ℤ)) {a : ι×Torus N} {c : ι}
    {x : Torus N} (h : x∈hitAnchors (fun i => reducedCells N (C i)) a c) :
    InBox (2*((k:ℤ)-1)) (liftPoint (a.2-x)) := by
  obtain ⟨u,hu,v,hv,E⟩ := mem_hitAnchors.mp h
  obtain ⟨u',hu',rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨v',hv',rfl⟩ := Finset.mem_image.mp hv
  have H := inBox_sub (shape_inBox (C c) ⟨v',hv'⟩) (shape_inBox (C a.1) ⟨u',hu'⟩)
  have he : a.2-x=reducePoint N (v'-u') := by
    rw [map_sub,sub_eq_sub_iff_add_eq_add]
    simpa [add_comm,add_left_comm,add_assoc] using E
  have HH : InBox (2*((k:ℤ)-1)) (v'-u') := by convert H using 1; ring
  rw [he,lift_reduce_box hN HH]
  exact HH

theorem localCell_bound (hN : 2*(2*((k:ℤ)-1))<(N:ℤ)) {a : ι×Torus N} {c : ι}
    {x : Torus N} (h : x∈hitAnchors (fun i => reducedCells N (C i)) a c)
    {p : Point} (hp : p∈(C a.1).cells) :
    InBox (3*((k:ℤ)-1)) (localCell x a p) := by
  have H := inBox_add (lift_anchor_bound C hN h) (shape_inBox (C a.1) ⟨p,hp⟩)
  change InBox _ (liftPoint (a.2-x)+p)
  convert H using 1; ring

omit [NeZero N] in
theorem reduce_localCell (x : Torus N) (a : ι×Torus N) (p : Point) :
    reducePoint N (localCell x a p)=a.2-x+reducePoint N p := by
  simp only [localCell,map_add,reduce_lift]

def localMinimum (C : ι → Shape k) (b : Bool) (x : Torus N) (a : ι×Torus N) : ℤ :=
  ((C a.1).cells.image (fun p => along b (localCell x a p))).min'
    (Finset.image_nonempty.mpr ⟨0,(C a.1).has_origin⟩)

omit [NeZero N] in
theorem localMinimum_le (b : Bool) (x : Torus N) (a : ι×Torus N) {p : Point} (hp : p∈(C a.1).cells) :
    localMinimum C b x a ≤ along b (localCell x a p) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)

omit [NeZero N] in
theorem localMinimum_realized (b : Bool) (x : Torus N) (a : ι×Torus N) :
    ∃ p∈(C a.1).cells, along b (localCell x a p)=localMinimum C b x a :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

omit [NeZero N] in
theorem along_local_sub (b : Bool) (x : Torus N) (a : ι×Torus N) (p q : Point) :
    along b (localCell x a p)-along b (localCell x a q) = along b p-along b q := by
  cases b <;> simp [localCell,along]

#print axioms localCell_bound
#print axioms localMinimum_realized
end KiwiLean.AuditA4
