import KiwiLean.R404.Dec26SegmentScale
/-! Outside incidences and blocking by a hard wire are SCALE-STABLE
deterministic predicates on integer rectangles, not fitted probabilities.
The proof also covers one-pixel and empty intersections. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def extendsOut (X D:Rect):Prop:=
 (X.xlo≤X.xhi ∧ X.ylo≤X.yhi) ∧
 (X.xlo<D.xlo ∨ D.xhi<X.xhi ∨ X.ylo<D.ylo ∨ D.yhi<X.yhi)
theorem outside_rect (X D:Rect):(X.sites\D.sites).Nonempty↔extendsOut X D:=by
  constructor
  · rintro ⟨z,h,b⟩
    change ¬(_≤z.1 ∧ z.1≤_ ∧ _≤z.2 ∧ z.2≤_) at b
    change _≤z.1 ∧ z.1≤_ ∧ _≤z.2 ∧ z.2≤_ at h
    change (_∧_)∧(_∨_∨_∨_)
    omega
  rintro ⟨⟨vx,vy⟩,lo|hi|low|high⟩
  · exact ⟨(X.xlo,X.ylo),⟨le_rfl,vx,le_rfl,vy⟩,fun a=>lo.not_ge a.1⟩
  · exact ⟨(X.xhi,X.yhi),⟨vx,le_rfl,vy,le_rfl⟩,fun a=>hi.not_ge a.2.1⟩
  · exact ⟨(X.xlo,X.ylo),⟨le_rfl,vx,le_rfl,vy⟩,fun a=>low.not_ge a.2.2.1⟩
  exact ⟨(X.xhi,X.yhi),⟨vx,le_rfl,vy,le_rfl⟩,fun a=>high.not_ge a.2.2.2⟩
theorem extends_scaled (X D:Rect){n:ℕ}(np:0<n):
    extendsOut (Frame.scaleRect X n) (Frame.scaleRect D n) ↔ extendsOut X D:=by
  have p:0<(n:ℤ):=by exact_mod_cast np
  simp only [extendsOut,Frame.scaleRect,mul_le_mul_iff_left₀ p,mul_lt_mul_iff_left₀ p]

theorem outside_bank_four {ρ:Type*}{N:ℕ}(V D:Rect)(cent:ρ→Site)(d r:ℕ)(i:Port ρ N):
    (bank cent d r i∩(V.sites\D.sites)).Nonempty ↔
      ∃s:Side,extendsOut (meetRects (bankPiece cent d r i s) V) D:=by
  constructor
  · rintro ⟨z,cm,vm,dm⟩
    obtain ⟨s,sm⟩:=(bank_is_four cent d r i z).mp cm
    refine ⟨s,(outside_rect ..).mp ⟨z,?_,dm⟩⟩
    rw [meetRects_sites]
    exact ⟨sm,vm⟩
  rintro ⟨s,ok⟩
  obtain ⟨z,meets,dm⟩:=(outside_rect ..).mpr ok
  rw [meetRects_sites] at meets
  exact ⟨z,(bank_is_four cent d r i z).mpr ⟨s,meets.1⟩,meets.2,dm⟩

theorem outside_bank_scaled {ρ:Type*}{N:ℕ}(V D:Rect)(cent:ρ→Site)(d r:ℕ)(i:Port ρ N){n:ℕ}(np:0<n):
    (bank (fun j=>magnify n (cent j)) (n*d) (n*r) i∩((Frame.scaleRect V n).sites\(Frame.scaleRect D n).sites)).Nonempty ↔
      (bank cent d r i∩(V.sites\D.sites)).Nonempty:=by
  rw [outside_bank_four,outside_bank_four]
  simp only [bankpiece_scaled,meet_scaled,extends_scaled _ _ np]

theorem clear_room_scaled (V D P Q:Rect)(k:ℕ){n:ℕ}(np:0<n):
    clearRoom (Frame.scaleRect V n) (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n) (n*k) ↔
      clearRoom V D P Q k:=by
  have rule (v d p q:Rect)(t:ℕ):
      clearRoom v d p q t ↔ ¬((meetRects v d).sites∩(p.grow t).sites).Nonempty ∧
        ¬((meetRects v d).sites∩(q.grow t).sites).Nonempty:=by
    rw [clearRoom,disjoint_left,meetRects_sites]
    constructor
    · intro no
      constructor
      · rintro ⟨z,⟨vz,dz⟩,pz⟩;exact no vz (Or.inl ⟨pz,dz⟩)
      rintro ⟨z,⟨vz,dz⟩,qz⟩;exact no vz (Or.inr ⟨qz,dz⟩)
    rintro ⟨np',nq'⟩ u vu (p'|q')
    · exact np' ⟨u,⟨vu,p'.2⟩,p'.1⟩
    exact nq' ⟨u,⟨vu,q'.2⟩,q'.1⟩
  rw [rule,rule]
  simp only [meet_scaled,grow_scaled,overlap_scaled _ _ np]

#print axioms outside_bank_scaled
#print axioms clear_room_scaled
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
