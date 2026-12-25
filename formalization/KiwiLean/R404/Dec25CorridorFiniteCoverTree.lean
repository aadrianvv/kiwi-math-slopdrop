import KiwiLean.R404.Dec25CorridorSeamTree

/-! A finite, adaptive binary decomposition of a polygonal box, with one
common stable pattern in every leaf.  Selecting extra forbidden levels
may depend on every preceding split. In particular previously created
gate-patch terminals do not increase the tree height. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set
open scoped Classical

structure Choice where
  vertical : Bool
  l : ℝ
  r : ℝ
  clearance : ℝ

def GoodChoice (w:Window)(X Y:Finset ℝ)(S:Set ℝ)(q:Choice):Prop:=
 (if q.vertical then w.l else w.b)<q.l ∧ q.l<q.r ∧ q.r<(if q.vertical then w.r else w.t) ∧
 q.l∉S ∧ q.r∉S ∧ 0<q.clearance ∧ 4*q.clearance<q.r-q.l ∧
 (∀x∈(if q.vertical then X else Y),3*q.clearance< |q.l-x| ∧ 3*q.clearance< |q.r-x|)

abbrev Addresses:=List (Choice×Bool)

/-- The input budget z bounds how many times a branch can split,
regardless of what extra coordinates earlier terminal queries introduce. -/
inductive PartitionRoom (X Y:Finset ℝ)(avoid:Addresses→(Finset ℝ×Finset ℝ)×Set ℝ):
    ℕ→Addresses→Window→Prop
  | leaf {n h w} (x:(levels X w.l w.r).card≤1)(y:(levels Y w.b w.t).card≤1):PartitionRoom X Y avoid n h w
  | branch {n h w} (q:Choice)(good:GoodChoice w (avoid h).1.1 (avoid h).1.2 (avoid h).2 q)
      (child:∀side,PartitionRoom X Y avoid n ((q,side)::h) (w.cut q.vertical side q.l q.r)):
      PartitionRoom X Y avoid (n+1) h w

theorem finite_polygon_partition (X Y:Finset ℝ)(avoid:Addresses→(Finset ℝ×Finset ℝ)×Set ℝ)
    (count:∀h,(avoid h).2.Countable)(w:Window):
    PartitionRoom X Y avoid (w.complexity X Y) [] w:=by
  suffices all : ∀n h (w:Window),w.complexity X Y≤n→PartitionRoom X Y avoid n h w by
    exact all _ [] w le_rfl
  intro n
  induction n with
  | zero =>
    intro h w small
    have z: (levels X w.l w.r).card+(levels Y w.b w.t).card≤0:=small
    exact .leaf (by omega) (by omega)
  | succ n ih =>
    intro h w small
    rcases split_window w X Y (avoid h).1.1 (avoid h).1.2 (avoid h).2 (count h) with stop|cut
    · exact .leaf stop.1 stop.2
    obtain ⟨vertical,a,b,δ,inside,ab,up,lo,hi,dp,sep,clear,dec⟩:=cut
    let q:Choice:=⟨vertical,a,b,δ⟩
    refine .branch q ⟨inside,ab,up,lo,hi,dp,sep,clear⟩ (fun side=>?_ )
    apply ih
    have j:=dec side
    exact Nat.le_of_lt_succ (j.trans_le small)

#print axioms finite_polygon_partition
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
