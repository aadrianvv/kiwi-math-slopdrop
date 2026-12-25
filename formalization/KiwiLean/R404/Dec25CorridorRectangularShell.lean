import KiwiLean.R404.Dec25CorridorSeamShellPrice
import KiwiLean.R404.Dec25CorridorRailGeometry

/-! A costed cut for an arbitrary Boolean combination of axis-aligned
rectangular windows, holes and ports. No gate-by-gate relay, clear-buffer
or terminal incidence inputs. Error only counts the two rows of regular
marks and two copies of the original finite cut levels. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Corridor ArmMenger MeasureTheory KiwiLean.R398.Arm
open scoped Classical BigOperators

theorem rectangular_panel_of_shell {K:ℝ}(kp:0≤K)
    (shell: ∀c:Site,∀r h:ℕ,1≤r → r≤h → (siteLaw critical).real {u | shellArms 2 u c r h}≤K*((r:ℝ)/h)^(5/4:ℝ)) :
    ∃ C ξ:ℝ,0<C ∧ 0<ξ ∧ ∀ {J:Type} {lo hi base:ℤ} {r h H n:ℕ} (X Y:Finset ℤ)
      (D:Set Site) (P Q:J→Set Site) (color:J→Bool), r+2≤h → 20≤r+(h+1) → r+(h+1)≤H → 0<r →
      (r:ℤ)+(h+1:ℕ)<hi-lo → (∀b,offLevels X (rail lo hi b) (h+1)) →
      FixedBy X Y D → (∀j,FixedBy X Y (P j)) → (∀j,FixedBy X Y (Q j)) →
      (∀z∈D,base≤z.2 ∧ z.2<base+((n*r:ℕ):ℤ)) →
      (∀j,∀a∈P j,∀b∈Q j,2*H<latticeDist a b) →
      (siteLaw critical).real {u | ∃j,
        let W:=D∩openSites (sameColour (color j) u)
        ¬(across W (P j) (Q j) ↔
          read (fun v=>W∩room lo hi v) (P j) (Q j)
            (fun i:RailI lo hi base r n (h+1) Y D=>boxAround (pointOf i) r) sideOf)} ≤
        (2*n:ℕ)*(K*((((r+2:ℕ):ℝ))/h)^(5/4:ℝ))+(2*Y.card:ℕ)*(C*((((r+(h+1):ℕ):ℝ))/H)^ξ) := by
  obtain ⟨C,ξ,c1,xp,raw⟩:=room_panel_of_shell shell
  refine ⟨C,ξ,c1,xp,?_⟩
  intro J lo hi base r h H n X Y D P Q color size low wide pos space clear inD inP inQ span apart
  let I:=RailI lo hi base r n (h+1) Y D
  let V:=Bool×{y//y∈Y}
  classical
  let _ : Fintype I := inferInstanceAs (Fintype (RailI lo hi base r n (h+1) Y D))
  let _ : Fintype V := inferInstanceAs (Fintype (Bool × {y//y∈Y}))
  let marks:I→Site:=pointOf
  let side:I→Bool:=sideOf
  let corners:V→Site:=railCorner lo hi Y
  have hge:r≤h+1:=by omega
  have le:lo≤hi:=by omega
  have amt:=raw (J:=J) size low wide marks side corners le (fun _=>D) P Q color
    (fun _ i=>rectangular_gate_buffer inD clear i)
    (fun _=>rectangular_gate_cover inD clear pos hge span)
    (fun j=>bank_gap_of_far corners (apart j))
    (fun j=>rectangular_terminal_safe (inP j) clear hge)
    (fun j=>rectangular_terminal_safe (inQ j) clear hge)
    (fun i j opp=>row_separated space i.val j.val opp)
  have ci : Fintype.card I ≤ 2*n := by
    simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using
      (Fintype.card_le_of_injective (fun i:I=>i.val) Subtype.val_injective)
  have cv : Fintype.card V = 2*Y.card := by simp [V]
  apply amt.trans
  rw [cv]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ci) (by positivity)) le_rfl

#print axioms rectangular_panel_of_shell
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end



