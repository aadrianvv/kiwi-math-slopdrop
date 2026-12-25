import KiwiLean.R404.Dec25CorridorStableRowLabels
import KiwiLean.R404.Dec25CorridorSlotProjection

/-! After choosing a generic origin, a cut of a finite polygon has one
fixed deterministic active-row bit vector on the whole mesh tail. All
gate labels here are the actual finite integer grid labels, not selected
representatives of convergent random clusters. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set
open KiwiLean.R404.GPSRoom
open scoped Classical Topology

theorem physical_row_labels {N:ℕ}(R:ℕ→ℝ)(rp:∀n,0 < R n)
    (lo hi base:ℕ→ℤ)(r w:ℕ→ℕ)(L U B p d:ℝ)
    (ll:Tendsto (fun n=>(lo n:ℝ)/R n) atTop (𝓝 L))(uu:Tendsto (fun n=>(hi n:ℝ)/R n) atTop (𝓝 U))
    (bb:Tendsto (fun n=>(base n:ℝ)/R n) atTop (𝓝 B))
    (step:Tendsto (fun n=>(r n:ℝ)/R n) atTop (𝓝 p))(wide:Tendsto (fun n=>(w n:ℝ)/R n) atTop (𝓝 d))
    (X Y:Finset ℝ)(x y:ℕ→ℝ→ℤ)
    (mx:∀u∈X,Tendsto (fun n=>(x n u:ℝ)/R n) atTop (𝓝 u))
    (my:∀u∈Y,Tendsto (fun n=>(y n u:ℝ)/R n) atTop (𝓝 u))
    (lout:L∉X)(uout:U∉X)
    (clean:∀j:Fin N,let k:=B+(j.val:ℝ)*p
      k∉Y ∧ ∀v∈Y,v≠k-d ∧ k+d≠v)
    (f:(↥X→Bool)→(↥Y→Bool)→Bool):
    ∃A:Bool×Fin N→Prop,∀ᶠ n in atTop,∀i:Bool×Fin N,
      (center (lo n) (hi n) (base n) (r n) i∈gridSet X Y (x n) (y n) f ∧
       offLevels (Finset.univ.image (fun v:↥Y=>y n v)) (center (lo n) (hi n) (base n) (r n) i).2 (w n)) ↔ A i:=by
  let a:=fun j:Bool=>if j then L else U
  let b:=fun j:Fin N=>B+(j.val:ℝ)*p
  let c:=fun n (i:Bool×Fin N)=>center (lo n) (hi n) (base n) (r n) i
  refine ⟨fun i=>f (fun v=>decide (a i.1 < v.val)) (fun v=>decide (b i.2 < v.val))=true ∧
    ∀v:↥Y,v.val < b i.2-d ∨ b i.2+d < v.val,Filter.eventually_all.mpr ?_⟩
  intro i
  have cx:Tendsto (fun n=>((c n i).1:ℝ)/R n) atTop (𝓝 (a i.1)):=by
    rcases i with ⟨e,j⟩
    cases e
    · exact uu
    exact ll
  have cy:Tendsto (fun n=>((c n i).2:ℝ)/R n) atTop (𝓝 (b i.2)):=by
    simpa only [c,center,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,mul_div_assoc,b] using
      bb.add (step.const_mul (i.2.val:ℝ))
  have outside: a i.1∉X:=by rcases i with ⟨e,j⟩; cases e; exact uout; exact lout
  have test:=cofinal_grid_site R rp (fun n=>c n i) cx cy X Y x y mx my outside (clean i.2).1
  have guard:=cofinal_off_level_bits (I:=↥Y) R rp (fun n v=>y n v) (fun v=>v.val) (fun n=>(c n i).2)
    w (fun v=>my _ v.property) cy wide (fun v=>(clean i.2).2 _ v.property)
  filter_upwards [test,guard] with n st gd
  exact and_congr (st f) gd

/-- All transverse inequalities at center, plus/minus width, can be made
strict for every resolution parameter AND every unbounded row index.
The allowance of countably many m is used before the R to infinity step. -/
theorem clear_physical_origin (Y:Finset ℝ)(p d:ℕ→ℝ){l r:ℝ}(lr:l < r):
    ∃b∈Ioo l r,∀m j:ℕ,let k:=b+(j:ℝ)*p m
      k∉Y ∧ ∀v∈Y,v≠k-d m ∧ k+d m≠v:=by
  let Z:Set ℝ:=range (fun q:ℕ×ℕ×↥Y×Fin 3=>q.2.2.1.val-(q.2.1:ℝ)*p q.1+
    (if q.2.2.2=1 then d q.1 else if q.2.2.2=2 then -d q.1 else 0))
  have count:Z.Countable:=countable_range _
  obtain ⟨b,avoid,reg⟩:=(count.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr lr)
  refine ⟨b,reg,?_⟩
  intro m j
  constructor
  · intro y
    apply avoid
    refine ⟨(m,j,⟨b+(j:ℝ)*p m,y⟩,0),?_⟩
    dsimp only;norm_num
  intro v hv
  constructor
  · intro h
    apply avoid
    refine ⟨(m,j,⟨v,hv⟩,1),?_⟩
    dsimp only at h ⊢
    norm_num
    linarith
  intro h
  apply avoid
  refine ⟨(m,j,⟨v,hv⟩,2),?_⟩
  dsimp only at h ⊢
  norm_num
  linarith

#print axioms physical_row_labels
#print axioms clear_physical_origin
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
