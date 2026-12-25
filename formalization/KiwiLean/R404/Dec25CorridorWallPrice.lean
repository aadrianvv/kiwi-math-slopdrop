import KiwiLean.R404.Dec25CorridorWallContact
import KiwiLean.R404.CutCollision

/-! Controlled replacement of wall contact by approach at a mesh patch.
Two genuine closed arms and one genuine open arm force the existing
mixed boundary collision, without an ordering hypothesis for the arms.
The extra disjoint arm makes the whole R/h wall covering negligible. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set MeasureTheory Shore
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped Classical BigOperators

theorem missed_wall_collision {c:Site}{r t:ℕ}{u:Config}(start:1≤r)(step:r+1≤t)
    (miss:wallMiss c r (t+1) u) : u∈collision c (r+1) t := by
  obtain ⟨⟨U,V,a,b,x,y,dis,colsU,colsV,ha,hb,hx,hy,w,z⟩,
    v,sv,f,far,q⟩:=missed_wall_arms start (by omega) miss
  let W := wallRoom c (t+1) u
  have up {d:Site} (h:backed c u d = false) : above false false c d := (backed_dark h).1
  have col {d:Site} (h:backed c u d = false) : u d = false := (backed_dark h).2
  have du : Disjoint U W := disjoint_left.mpr
    (fun p a b=>Bool.false_ne_true ((col (colsU a).1).symm.trans b.1.1))
  have dv : Disjoint V W := disjoint_left.mpr
    (fun p a b=>Bool.false_ne_true ((col (colsV a).1).symm.trans b.1.1))
  apply collide (ω:=u) (s:=false) (t:=false) (i:=false) (j:=true)
    (A:=U) (B:=W) (C:=V) step ha sv hb _ _ _ w q z du dis dv.symm
    (fun _ a _=>up (colsU a).1) (fun _ a _=>a.1.2)
    (fun _ a=>col (colsU a).1) (fun _ a=>a.1.1) (fun _ a=>col (colsV a).1)
  all_goals change ¬latticeDist c _≤t; omega

def eitherWallMiss (c:Site)(r t:ℕ) : Set Config :=
  {u|wallMiss c r (t+1) u} ∪ flipColors ⁻¹' {u|wallMiss c r (t+1) u}

theorem finite_wall_bound {ε:ℝ} (pos:0<ε) :
    ∃ K:ℕ,1≤K ∧ ∃ N:ℕ,1≤N ∧ ∀ {r t:ℕ}, N≤r → K*(r+1)<t → ∀ C:Finset Site,
      (t:ℝ) * (siteLaw critical).real (⋃c∈C,eitherWallMiss c r t)
        ≤ (C.card:ℝ) * (ε * (r+1:ℕ)) := by
  obtain ⟨K,kp,N,np,price⟩:=collision_bound (ε:=ε/2) (by linarith)
  refine ⟨K,kp,N,np,?_⟩
  intro r t nrow scale C
  have s:r+1≤t:=((Nat.le_mul_of_pos_left _ kp).trans scale.le)
  have each (c:Site) : (t:ℝ) * (siteLaw critical).real (eitherWallMiss c r t) ≤ ε * (r+1:ℕ) := by
    let B:=collision c (r+1) t
    have incl:{u|wallMiss c r (t+1) u}⊆B:=fun _ h=>missed_wall_collision (by omega) s h
    have bt: (siteLaw critical).real (eitherWallMiss c r t) ≤
        (siteLaw critical).real B + (siteLaw critical).real B := by
      exact (measureReal_mono (Set.union_subset_union incl (Set.preimage_mono incl))).trans
        ((measureReal_union_le ..).trans (add_le_add le_rfl (flip_le B)))
    apply (mul_le_mul_of_nonneg_left bt (Nat.cast_nonneg t)).trans
    have w:=price c (r+1) t (by omega) scale
    change (t:ℝ)*((siteLaw critical).real (collision c (r+1) t) +
      (siteLaw critical).real (collision c (r+1) t))≤_
    linarith only [w]
  calc _ ≤ (t:ℝ) * ∑ c ∈ C,(siteLaw critical).real (eitherWallMiss c r t) :=
           mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le ..) (Nat.cast_nonneg t)
       _ = ∑ c ∈ C,(t:ℝ) * (siteLaw critical).real (eitherWallMiss c r t) := Finset.mul_sum ..
       _ ≤ ∑ _ ∈ C, ε*(r+1:ℕ) := Finset.sum_le_sum (fun c _=>each c)
       _ = _ := by simp

#print axioms missed_wall_collision
#print axioms finite_wall_bound
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

