import KiwiLean.R404.Dec26ExteriorPricesScale
import KiwiLean.R404.Dec26CompiledPositiveAtlas
import KiwiLean.R404.Dec26UnbiasedCap
/-! All atom board/terminal coordinates dilate EXACTLY, including empty
or singleton clips. The strict one-site collar decision and deterministic
outside incidence remain exactly the same Boolean coefficients across
integer magnifications. This is not a scaling assertion about lattice paths. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem vertex_scaled {ρ:Type*}{N:ℕ}(cent:ρ→Site)(d r n:ℕ)(i:Port ρ N):
    vertexCenter (fun j=>magnify n (cent j)) (n*d) (n*r) i=magnify n (vertexCenter cent d r i):=
  center_scaled (cent i.1) d r n i.2.2
theorem room_box_scaled {ρ:Type*}(cent:ρ→Site)(d n:ℕ)(j:ρ):
    Rect.box (magnify n (cent j)) (2*(n*d))=Frame.scaleRect (Rect.box (cent j) (2*d)) n:=by
  rw [show 2*(n*d)=n*(2*d) by ring,box_scaled]
theorem atom_board_scaled {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d n:ℕ)(v:Atom ρ N):
    atomBoard (Frame.scaleRect D n) (fun j=>magnify n (cent j)) (n*d) v=
      Frame.scaleRect (atomBoard D cent d v) n:=by
  unfold atomBoard
  rw [room_box_scaled,meet_scaled]
theorem atom_ports_scaled {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r n:ℕ)(v:Atom ρ N):
    atomPorts (Frame.scaleRect D n) (fun j=>magnify n (cent j)) (n*d) (n*r) v=
      (Frame.scaleRect (atomPorts D cent d r v).1 n,Frame.scaleRect (atomPorts D cent d r v).2 n):=by
  obtain ⟨e,mode,s,t⟩:=v
  rcases mode with _|b
  · simp only [atomPorts,bankpiece_scaled]
  cases b <;> simp only [atomPorts,bankpiece_scaled,sides_scaled]
theorem gate_choice_scaled {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r H:ℕ)(i:Port ρ N)
    {n:ℕ}(np:0<n)(hp:0<H):
    interiorGate (Frame.scaleRect D n) (fun j=>magnify n (cent j)) (n*d) (n*r) (n*H-1) i ↔
      interiorGate D cent d r (H-1) i:=by
  unfold interiorGate
  rw [vertex_scaled,show n*H-1+2=n*H+1 by have p:=Nat.mul_pos np hp;omega,
    show H-1+2=H+1 by omega,unbiased_cap_choice _ _ _ _ np]
  have base:=unbiased_cap_choice D (vertexCenter cent d r i) 1 H Nat.zero_lt_one
  simpa only [one_mul,magnify,Frame.scaleRect,Nat.cast_one,mul_one] using base.symm

theorem atom_leg_scaled {ρ:Type*}{N:ℕ}(D P Q:Rect)(cent:ρ→Site)(d r H k:ℕ)(T:Atom ρ N→Prop)
    (e:ChartLeg ρ N){n:ℕ}(np:0<n)(hp:0<H):
    atomLeg (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n)
      (fun j=>magnify n (cent j)) (n*d) (n*r) (n*H-1) (n*k) T e ↔
    atomLeg D P Q cent d r (H-1) k T e:=by
  unfold atomLeg
  dsimp only
  simp only [room_box_scaled,clear_room_scaled _ _ _ _ _ np,outsideBit,outside_bank_scaled _ _ _ _ _ _ np,
    gate_choice_scaled _ _ _ _ _ _ np hp,side_active_scaled _ _ np]

#print axioms atom_leg_scaled
#print axioms atom_board_scaled
#print axioms atom_ports_scaled
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
