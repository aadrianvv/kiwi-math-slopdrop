import KiwiLean.R404.QuadMinimum
import KiwiLean.R404.RingRoughFreePanel

/-! Translation to the exact integer crossing signals. The
slab has two extra wired columns beyond the two terminals, hence
the fixed three-unit shift. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Prefix
open KiwiLean.R404.Triangular.QuadLimit

def box (w : ℕ) (b h : ℤ) : Rect := ⟨w,2*(w:ℤ),b,h⟩
def west (w : ℕ) (b l : ℤ) : Rect := ⟨w,w,b,l⟩
def east (w : ℕ) (b r : ℤ) : Rect := ⟨2*(w:ℤ),2*(w:ℤ),b,r⟩

def observe (w : ℕ) (b h l r : ℤ) := link (box w b h) (west w b l) (east w b r) true

def offset : Site := (3,0)

theorem read (w n : ℕ) (b h l r : ℤ) :
    observe w b h l r n =
      shiftConfig (-offset) ⁻¹' posts (w*n+2) (b*n) (h*n) (l*n) (r*n) := by
  ext ω
  let D := (stretch (box w b h) n).sites ∩ {z | ω z = true}
  let U := QuadLimit.strip (w*n+2) (b*n) (h*n) ∩ openSites (shiftConfig (-offset) ω)
  have f (x) : offset+x ∈ U ↔ x ∈ D := by
    simp only [U,D,QuadLimit.strip,box,openSites,shiftConfig,stretch,Rect.sites,Set.mem_ofPred_eq,
      mem_inter_iff,neg_add_cancel_left]
    simp only [offset,Prod.fst_add,Prod.snd_add,zero_add,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,mul_assoc]
    apply and_congr _ Iff.rfl
    omega
  have g (x) : -offset+x ∈ D ↔ x ∈ U := by rw [← f,add_neg_cancel_left]
  constructor
  · rintro ⟨x,hx,y,hy,p⟩
    refine ⟨_,_,?_,?_,?_,?_,p.add_left offset (fun _ m => (f _).mpr m)⟩
    all_goals
      simp only [west,east,stretch,Rect.sites,Set.mem_ofPred_eq,offset,Prod.fst_add,Prod.snd_add,
        zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at hx hy ⊢
      omega
  rintro ⟨x,y,xl,xh,yr,yh,p⟩
  have walk : Walk D (-offset+x) (-offset+y) := p.add_left _ (fun _ m => (g _).mpr m)
  have a := walk.1.1
  have c := walk.target_mem.1
  refine ⟨_,?_,_,?_,walk⟩
  all_goals
    simp only [box,west,east,stretch,Rect.sites,Set.mem_ofPred_eq,offset,Prod.fst_add,Prod.snd_add,
      Prod.fst_neg,Prod.snd_neg,neg_zero,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      mul_assoc] at xl xh yr yh a c ⊢
    omega

#print axioms read

end Banks.Exact.Prefix
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
