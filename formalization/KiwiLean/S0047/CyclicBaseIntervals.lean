import KiwiLean.S0047.NarrowLeadingCapacity
import KiwiLean.S0047.RimRows
import OAI.RepresentationTheory.Saxl.HorizontalRemoval
/-! Exact interval recovery on the finite Young lattice. If dropping a rectangle
from the upper diagram leaves too little area, every admissible target contains
its corner. Dually adding a corner to the lower diagram cannot exceed the known
target degree. This certifies whole intervals, rather than evaluating every partition. -/
namespace KiwiLean.S0047.BaseCert
open Finset OAI.Saxl
open scoped BigOperators

def mass (n:ℕ) (f:ℕ→ℕ):ℕ:=((List.range n).map f).sum
theorem mass_eq (n:ℕ) (f:ℕ→ℕ):mass n f=∑i∈range n,f i:=by
  induction n with
  | zero=>simp [mass]
  | succ n ih=>simpa [mass,List.range_succ,Finset.sum_range_succ] using congrArg (·+f n) ih
theorem mass_mono {n:ℕ}{f g:ℕ→ℕ}(H:∀i,i<n→f i≤g i):mass n f≤mass n g:=by
  rw [mass_eq,mass_eq];exact sum_le_sum (fun i hi=>H i (mem_range.mp hi))

def lowerCut (l:ℕ→ℕ) (i k y:ℕ):ℕ:=if y ≤ i then max (l y) k else l y
def upperCut (u:ℕ→ℕ) (i k y:ℕ):ℕ:=if i≤y then min (u y) k else u y
def Between (n:ℕ) (f l u:ℕ→ℕ):Prop:=∀i,i<n→l i≤f i ∧ f i≤u i

theorem upper_between {n:ℕ} {f l u:ℕ→ℕ} (mono:Antitone f) (b:Between n f l u)
    {i k:ℕ} (hit:f i≤k):Between n f l (upperCut u i k):=by
  intro j hj;obtain ⟨hl,hu⟩:=b j hj
  refine ⟨hl,?_⟩;unfold upperCut;split
  next h=>exact le_min hu ((mono h).trans hit)
  next _=>exact hu

theorem lower_between {n:ℕ} {f l u:ℕ→ℕ} (mono:Antitone f) (b:Between n f l u)
    {i k:ℕ} (hit:k≤f i):Between n f (lowerCut l i k) u:=by
  intro j hj;obtain ⟨hl,hu⟩:=b j hj
  refine ⟨?_,hu⟩;unfold lowerCut;split
  next h=>exact max_le hl (hit.trans (mono h))
  next _=>exact hl

def fitsLower (n q:ℕ)(l u x:ℕ→ℕ):Bool:=
  (List.range n).all fun i=>decide (x i≤l i) || decide (mass n (upperCut u i (x i-1))<q)
def fitsUpper (n q:ℕ)(l u y:ℕ→ℕ):Bool:=
  (List.range n).all fun i=>decide (u i≤y i) || decide (q<mass n (lowerCut l i (y i+1)))

theorem tighten {n q:ℕ} {f l u x y:ℕ→ℕ} (mono:Antitone f) (tot:mass n f=q) (bounds:Between n f l u)
    (lo:fitsLower n q l u x=true)(hi:fitsUpper n q l u y=true):Between n f x y:=by
  intro i h
  have E:=List.all_eq_true.mp lo i (List.mem_range.mpr h)
  have F:=List.all_eq_true.mp hi i (List.mem_range.mpr h)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at E F
  constructor
  · rcases E with H|H
    · exact H.trans (bounds i h).1
    · by_contra! no
      have W:=upper_between mono bounds (i:=i) (k:=x i-1) (by omega)
      have :=mass_mono (fun j hj=>(W j hj).2);omega
  · rcases F with H|H
    · exact (bounds i h).2.trans H
    · by_contra! no
      have W:=lower_between mono bounds (i:=i) (k:=y i+1) (by omega)
      have :=mass_mono (fun j hj=>(W j hj).1);omega

theorem height_le_area (μ:YoungDiagram):μ.colLen 0≤μ.card:=by
  have W:∀i:Fin (μ.colLen 0),1≤μ.rowLen i.val:=by
    intro i;exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
  have E:∑_i:Fin (μ.colLen 0),(1:ℕ)≤∑i:Fin (μ.colLen 0),μ.rowLen i.val:=sum_le_sum (fun i _=>W i)
  simpa [NarrowGate.total_rows] using E

theorem physical_mass (μ:YoungDiagram){n:ℕ}(h:μ.card≤n):mass n μ.rowLen=μ.card:=by
  rw [mass_eq];exact rowPrefix_eq_card μ ((height_le_area μ).trans h)
theorem physical_zero (μ:YoungDiagram){n:ℕ}(h:μ.card≤n)(i:ℕ)(hi:n ≤ i):μ.rowLen i=0:=by
  by_contra! no
  have hit:(i,0)∈μ:=YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have T:=YoungDiagram.mem_iff_lt_colLen.mp hit;have A:=height_le_area μ;omega

#print axioms tighten
#print axioms physical_mass
end KiwiLean.S0047.BaseCert
