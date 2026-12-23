import KiwiLean.R412.SearchTapeUpdate
import KiwiLean.R412.SearchLPTapeDot

/-! Complete normalization cost for every row of an executed matrix. The
squared norm is computed from stored coordinates, with all partial sums
on the common current grid, and the number of doublings is bounded even
when the whole row vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Finset Adaptive Adaptive.Rescale
variable {m : ℕ}

def scaledBill (m w : ℕ) := 1+m*(2*m+qUnit w+7)+(m+1)*(m+2)+3

theorem scalarRow_work (r : Word) (x : TapeRow m) (w : ℕ) (hw : 1≤w)
    (rr : r.length≤w) (h : ∀j,(x.fetch j).1.width≤w) :
    (scalarRow r x).2≤scaledBill m w := by
  apply tabulate_work _ (2*m+qUnit w+4)
  intro j
  change (x.fetch j).2+(mulQ (integral r) _).2+2≤_
  have X := fetch_work x j
  have P := mulQ_work _ _ (show (integral r).width≤w from max_le rr hw) (h j)
  omega

def normWidth (m B L : ℕ) := B+B+m+L+4
def normBill (m B L : ℕ) :=
  let w := normWidth m B L
  dotCharge m w+(2+(L+1)*normCharge (w+(L+1)+2))+scaledBill m w+3

theorem ready_normalization {ι : Type} {a : ι→Point m} {B : ℕ} (H : Ready a B)
    (i : ι) (x : TapeRow m) (hx : x.point=a i) (ok : x.ok) (L : ℕ) :
    (normRow L x).2≤normBill m B L := by
  let k := B+B+m+L+3
  let w := normWidth m B L
  obtain ⟨d,hd,bd,hg⟩ := H.fixed
  have near : size x.point≤((2:ℚ)^0)^2 := by simpa [hx] using H.bound i
  have grid' : Fixed d x.point := hx ▸ hg i
  have hi (j) : (x.fetch j).1.width≤w := by
    apply (ok j).2
    exact ((grid'.short hd bd near j).mono (c:=k) (by dsimp only [k]; omega)).within
  have sum (S : Finset (Fin m)) : Within w (∑j∈S,x.point j*x.point j) := by
    exact ((partial_dot_bits hd bd grid' grid' near near S).mono (c:=k) (by dsimp only [k]; omega)).within
  have hp : 1≤w := by dsimp [w,normWidth]; omega
  let z := scanDot x x; let r := factorTape z.1 (L+1)
  have Z : z.2≤dotCharge m w := scanDot_cost x x hp (fun j => ⟨hi j,hi j⟩) sum
  have zw : z.1.width≤w := (dot_certified x x).2 w (by
    rw [scanDot_reads]; exact sum univ)
  have R : r.2≤2+(L+1)*normCharge (w+(L+1)+2) := factorTape_work z.1 (L+1) w zw (L+1) le_rfl
  have S := scalarRow_work r.1 x w hp ((factorTape_length z.1 (L+1)).trans
    (by dsimp [w,normWidth]; omega)) hi
  change z.2+r.2+(scalarRow r.1 x).2+3≤dotCharge m w+(2+(L+1)*normCharge (w+(L+1)+2))+scaledBill m w+3
  omega

#print axioms ready_normalization
end KiwiLean.R412.BitWork
