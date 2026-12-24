import KiwiLean.S0047.TwoRowShapeGeometry

/-! Four independent counts of column heights. All small-check inputs below
are literal row lists, not unverified encodings of Young diagrams. -/
namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl
noncomputable section

def size (a b c d:ℕ) := a+2*b+3*c+4*d
def four (a b c d:ℕ) := hAdd (hAdd (rect 1 a) (rect 2 b)) (hAdd (rect 3 c) (rect 4 d))
def val (a b c d i:ℕ) := (if i<1 then a else 0)+(if i<2 then b else 0)+(if i<3 then c else 0)+(if i<4 then d else 0)
def height (a b c d:ℕ) := if 0<d then 4 else if 0<c then 3 else if 0<b then 2 else if 0<a then 1 else 0
def rows (a b c d:ℕ) := (List.range (height a b c d)).map (val a b c d)
def balance (n:ℕ) := four (n%2) (n/2) 0 0
def Good (a b c d:ℕ) := SomeSign (balance (size a b c d)) (four a b c d)

theorem four_row (a b c d i:ℕ) : (four a b c d).rowLen i=val a b c d i := by
  simp only [four,hAdd_row,rect_row,val];omega

theorem four_card (a b c d:ℕ) : (four a b c d).card=size a b c d := by
  simp only [four,hAdd_card,rect_card,size];omega

theorem four_height (a b c d:ℕ) : (four a b c d).colLen 0=height a b c d := by
  apply col_via_rows;intro i;rw [four_row,val,height];split_ifs <;>omega

theorem four_rows (a b c d:ℕ) : (four a b c d).rowLens=rows a b c d :=by
  simp only [YoungDiagram.rowLens,four_height,rows];apply List.map_congr_left;intro i _;exact four_row _ _ _ _ _

theorem balance_card (n:ℕ) : (balance n).card=n :=by rw [balance,four_card,size];omega

theorem four_add (a b c d e f g h:ℕ) :
    hAdd (four a b c d) (four e f g h)=four (a+e) (b+f) (c+g) (d+h) :=by
  apply eq_of_rows;intro i;rw [hAdd_row,four_row,four_row,four_row];simp only [val];split_ifs <;>omega

theorem balanced_join {a b c d e f g h:ℕ} (even:size e f g h%2=0)
    (A:Good a b c d) (B:Good e f g h) : Good (a+e) (b+f) (c+g) (d+h) :=by
  have E: hAdd (balance (size a b c d)) (balance (size e f g h))=balance (size (a+e) (b+f) (c+g) (d+h)) :=by
    simp only [balance,four_add];congr 1 <;>dsimp [size] at * <;>omega
  have H:=A.horizontal B
  rw [E,four_add] at H;exact H

theorem join_many {a b c d e f g h:ℕ} (even:size e f g h%2=0) (A:Good a b c d) (B:Good e f g h) (t:ℕ) :
  Good (a+t*e) (b+t*f) (c+t*g) (d+t*h) :=by
  induction t with
  | zero=>simpa using A
  | succ t ih=>simpa only [Nat.succ_mul,Nat.add_assoc] using balanced_join even ih B

theorem four_represents (μ:YoungDiagram) (H:μ.colLen 0≤4) :
    four (μ.rowLen 0-μ.rowLen 1) (μ.rowLen 1-μ.rowLen 2) (μ.rowLen 2-μ.rowLen 3) (μ.rowLen 3)=μ :=by
  apply eq_of_rows;intro i;rw [four_row,val]
  have h0:=μ.rowLen_anti 0 1 (by decide);have h1:=μ.rowLen_anti 1 2 (by decide);have h2:=μ.rowLen_anti 2 3 (by decide)
  by_cases e : 4 ≤ i
  · rw [rowLen_zero_of_height_le _ (H.trans e)];split_ifs <;>omega
  · interval_cases i <;>simp <;>omega

end
end KiwiLean.S0047.Shape.ArmPacket
