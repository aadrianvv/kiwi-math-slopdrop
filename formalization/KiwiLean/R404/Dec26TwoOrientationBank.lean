import KiwiLean.R404.Dec26OpenOnlyBankPanel

/-! Scale-correct, two-orientation panel theorem. A positive integer
magnification scales each terminal exactly, including whether a
zero-length corner tail was suppressed. Axis switching acts in the
original field, not by using another coupled sample. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def turn (b:Bool)(z:Site):Site:=if b then (z.2,z.1) else z
theorem turn_inv (b:Bool)(z:Site):turn b (turn b z)=z:=by cases b <;>rfl
theorem turn_edge (b:Bool){u v:Site}(h:adjacent u v):adjacent (turn b u) (turn b v):=by
  cases b
  · exact h
  obtain ⟨x,y⟩:=u
  obtain ⟨X,Y⟩:=v
  change adjacent (y,x) (Y,X)
  have f:=(Frame.enum_adjacent x y X Y).mp h
  apply (Frame.enum_adjacent ..).mpr
  omega

theorem across_turn (b:Bool)(U P Q:Set Site):
    across ((turn b) ⁻¹' U) ((turn b) ⁻¹' P) ((turn b) ⁻¹' Q) ↔ across U P Q:=by
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    exact ⟨_,hx,_,hy,map_walk_eq path (turn b) (fun _ info=>info)
      (fun _ _ e=>Or.inr (turn_edge b e))⟩
  rintro ⟨x,hx,y,hy,path⟩
  refine ⟨turn b x,?_,turn b y,?_,map_walk_eq path (turn b) ?_ (fun _ _ e=>Or.inr (turn_edge b e))⟩
  · simpa only [mem_preimage,turn_inv] using hx
  · simpa only [mem_preimage,turn_inv] using hy
  intro z hz
  simpa only [mem_preimage,turn_inv] using hz

def rectangles_turn (b:Bool)(R:Rect):Rect:=
  if b then ⟨R.ylo,R.yhi,R.xlo,R.xhi⟩ else R
theorem rectangles_turn_sites (b:Bool)(R:Rect):
    (rectangles_turn b R).sites=(turn b) ⁻¹' R.sites:=by
  cases b
  · rfl
  ext ⟨x,y⟩
  simp only [rectangles_turn,turn,ite_true,Rect.sites,mem_ofPred_eq,mem_preimage]
  tauto

namespace Frame
def scaled (D:Frame)(n:ℕ)(hn:0<n):Frame:=
  have np:0<(n:ℤ):=by exact_mod_cast hn
  ⟨D.a*n,D.b*n,D.l*n,D.h*n,D.s*n,D.p*n,D.t*n,D.q*n,
    mul_lt_mul_of_pos_right D.wide np,mul_lt_mul_of_pos_right D.tall np,
    mul_le_mul_of_nonneg_right D.ls np.le,mul_lt_mul_of_pos_right D.sp np,
    mul_le_mul_of_nonneg_right D.ph np.le,mul_le_mul_of_nonneg_right D.lt' np.le,
    mul_lt_mul_of_pos_right D.tq np,mul_le_mul_of_nonneg_right D.qh np.le⟩
def scaleRect (R:Rect)(n:ℕ):Rect:=⟨R.xlo*n,R.xhi*n,R.ylo*n,R.yhi*n⟩
theorem scale_lo (D:Frame)(n:ℕ)(hn:0<n)(i:Piece):
    (D.scaled n hn).loPort i=scaleRect (D.loPort i) n:=by
  have np:0<(n:ℤ):=by exact_mod_cast hn
  cases i <;>simp only [loPort,scaled,row,col,mul_lt_mul_iff_left₀ np]
  all_goals first | rfl | split_ifs <;> rfl
theorem scale_hi (D:Frame)(n:ℕ)(hn:0<n)(i:Piece):
    (D.scaled n hn).hiPort i=scaleRect (D.hiPort i) n:=by
  have np:0<(n:ℤ):=by exact_mod_cast hn
  cases i <;>simp only [hiPort,scaled,row,col,mul_lt_mul_iff_left₀ np]
  all_goals first | rfl | split_ifs <;> rfl

def readIn (O:Set Site) (b:Bool) (D P Q:Rect):Prop:=
  across (O∩(rectangles_turn b D).sites) (rectangles_turn b P).sites (rectangles_turn b Q).sites

theorem readIn_eq (b:Bool)(O:Set Site)(D P Q:Rect):
    readIn O b D P Q ↔ across (((turn b) ⁻¹' O)∩D.sites) P.sites Q.sites:=by
  unfold readIn
  simp only [rectangles_turn_sites]
  rw [←across_turn b (((turn b) ⁻¹' O)∩D.sites) P.sites Q.sites]
  have same:(turn b) ⁻¹' ((turn b) ⁻¹' O)=O:=by ext;simp only [mem_preimage,turn_inv]
  rw [preimage_inter,same]

theorem oriented_dual (D:Frame)(b:Bool)(O:Set Site):
    (¬readIn Oᶜ b D.roomRect D.westRect D.eastRect) ↔
      ∃i j, readIn O b D.roomRect (D.loPort i) (D.hiPort j):=by
  simp only [readIn_eq,preimage_compl]
  exact D.blue_absence_as_open ((turn b) ⁻¹' O)

#print axioms scale_lo
#print axioms scale_hi
#print axioms oriented_dual
end Frame
end
end KiwiLean.R404.Triangular.Drive.BankDual

