import KiwiLean.R404.Dec25CorridorSlitRectangles
import KiwiLean.R404.RingWiredExterior

/-! The terminal of a wired paint patch in the actual six-neighbor
triangular lattice is not the whole square rim. In axial coordinates
two of the four diagonal corners have no inward neighbor. The four
segments below are a literal disjoint-sided representation, valid even
for a singleton painted patch. No probabilistic corner error is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set

def Rect.outsideSides (q:Rect):Set Site:={z|
   (z.1=q.xlo-1 ∧ q.ylo≤z.2 ∧ z.2≤q.yhi+1) ∨
   (z.1=q.xhi+1 ∧ q.ylo-1≤z.2 ∧ z.2≤q.yhi) ∨
   (z.2=q.ylo-1 ∧ q.xlo≤z.1 ∧ z.1≤q.xhi) ∨
   (z.2=q.yhi+1 ∧ q.xlo≤z.1 ∧ z.1≤q.xhi)}

theorem exact_paint_shoulder (q:Rect)(nx:q.xlo≤q.xhi)(ny:q.ylo≤q.yhi):
    shore q.sites \ q.sites = q.outsideSides:=by
  ext z
  change ((∃v,v∈q.sites ∧ adjacent z v) ∧ z∉q.sites) ↔ _
  constructor
  · rintro ⟨⟨v,hv,edge⟩,out⟩
    change q.xlo≤v.1 ∧ v.1≤q.xhi ∧ q.ylo≤v.2 ∧ v.2≤q.yhi at hv
    change ¬(q.xlo≤z.1 ∧ z.1≤q.xhi ∧ q.ylo≤z.2 ∧ z.2≤q.yhi) at out
    simp only [adjacent,abs_eq (by norm_num : (0:ℤ)≤1)] at edge
    change _ ∨ _ ∨ _ ∨ _
    omega
  · intro sides
    change _ ∨ _ ∨ _ ∨ _ at sides
    constructor
    · rcases sides with ⟨hx,l,r⟩|⟨hx,l,r⟩|⟨hy,l,r⟩|⟨hy,l,r⟩
      · by_cases yy:z.2≤q.yhi
        · exact ⟨(q.xlo,z.2),⟨le_rfl,nx,l,yy⟩,Or.inl ⟨by change |q.xlo-z.1|=1;rw [hx];simp,rfl⟩⟩
        · refine ⟨(q.xlo,q.yhi),⟨le_rfl,nx,ny,le_rfl⟩,Or.inr (Or.inr ⟨?_,?_⟩)⟩
          · change q.xlo+q.yhi=z.1+z.2
            omega
          change |q.xlo-z.1|=1
          rw [hx];simp
      · by_cases yy:q.ylo≤z.2
        · exact ⟨(q.xhi,z.2),⟨nx,le_rfl,yy,r⟩,Or.inl ⟨by change |q.xhi-z.1|=1;rw [hx];simp,rfl⟩⟩
        · refine ⟨(q.xhi,q.ylo),⟨nx,le_rfl,le_rfl,ny⟩,Or.inr (Or.inr ⟨?_,?_⟩)⟩
          · change q.xhi+q.ylo=z.1+z.2
            omega
          change |q.xhi-z.1|=1
          rw [hx];simp
      · exact ⟨(z.1,q.ylo),⟨l,r,le_rfl,ny⟩,Or.inr (Or.inl ⟨rfl,by change |q.ylo-z.2|=1;rw [hy];simp⟩)⟩
      · exact ⟨(z.1,q.yhi),⟨l,r,ny,le_rfl⟩,Or.inr (Or.inl ⟨rfl,by change |q.yhi-z.2|=1;rw [hy];simp⟩)⟩
    · change ¬(q.xlo≤z.1 ∧ z.1≤q.xhi ∧ q.ylo≤z.2 ∧ z.2≤q.yhi)
      omega

theorem terminal_sites_off_paint {D P Q A B:Set Site}
    (left:∀x∈D,x∈P ↔ x∈A)(right:∀x∈D,x∈Q ↔ x∈B):
    across D P Q ↔ across D A B:=by
  constructor
  · rintro ⟨a,p,b,q,w⟩
    exact ⟨a,(left a w.1).mp p,b,(right b w.target_mem).mp q,w⟩
  rintro ⟨a,p,b,q,w⟩
  exact ⟨a,(left a w.1).mpr p,b,(right b w.target_mem).mpr q,w⟩

theorem across_paint_sides {D P:Set Site}(q:Rect)(nx:q.xlo≤q.xhi)(ny:q.ylo≤q.yhi)(miss:Disjoint D q.sites):
    across D P (shore q.sites) ↔ across D P q.outsideSides:=by
  apply terminal_sites_off_paint (fun _ _=>Iff.rfl)
  intro x h
  rw [←exact_paint_shoulder q nx ny]
  exact ⟨fun a=>⟨a,disjoint_left.mp miss h⟩,fun a=>a.1⟩

#print axioms exact_paint_shoulder
#print axioms across_paint_sides
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

