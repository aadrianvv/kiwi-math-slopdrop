import KiwiLean.R404.Dec26ExteriorCollarPiece
import KiwiLean.R404.Dec26DualFrame

/-! Exact ordinary banks for a deterministic outer collar. In a clipped
integer room the true exterior shoulder, as read by a vertex of the
original board, is *exactly* a union of those of the four physical sides
which are exposed in this room. There is no diagonal corner correction. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def exposed (V D:Rect):Set Site:={z|
  (V.xlo<D.xlo ∧ z.1=D.xlo) ∨ (D.xhi<V.xhi ∧ z.1=D.xhi) ∨
  (V.ylo<D.ylo ∧ z.2=D.ylo) ∨ (D.yhi<V.yhi ∧ z.2=D.yhi)}

theorem exact_shoulder (V D:Rect){z:Site}(h:z∈V.sites∩D.sites):
    z∈shore (V.sites \ D.sites)↔z∈exposed V D:=by
  obtain ⟨x,y⟩:=z
  rw [Frame.shore_six]
  simp only [mem_sdiff,Rect.sites,exposed,mem_ofPred_eq] at h ⊢
  change (V.xlo≤x ∧ x≤V.xhi ∧ V.ylo≤y ∧ y≤V.yhi) ∧
    (D.xlo≤x ∧ x≤D.xhi ∧ D.ylo≤y ∧ y≤D.yhi) at h
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩:=h
  omega

/-- At most three ordinary positive path bits (two if a bank is off
the outside), plus the two deterministic incidences. This identity
does not assign a probabilistic color to the exterior. -/
theorem exterior_road (V D:Rect)(small:V.smallFor D)(W P Q:Set Site)
    (s:W⊆V.sites∩D.sites):
    across (W∪(V.sites \ D.sites)) P Q ↔ across W P Q ∨
      (((P∩(V.sites \ D.sites)).Nonempty ∨ across W P (exposed V D)) ∧
       ((Q∩(V.sites \ D.sites)).Nonempty ∨ across W Q (exposed V D))):=by
  have act (B:Set Site):across W B (shore (V.sites \ D.sites))↔across W B (exposed V D):=by
    constructor
    · rintro ⟨a,ma,b,mb,p⟩
      exact ⟨a,ma,b,(exact_shoulder V D (s p.target_mem)).mp mb,p⟩
    rintro ⟨a,ma,b,mb,p⟩
    exact ⟨a,ma,b,(exact_shoulder V D (s p.target_mem)).mpr mb,p⟩
  rw [wired_with_contacts (exterior_connected V D small)]
  simp only [reaches,act]

#print axioms exact_shoulder
#print axioms exterior_road
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
