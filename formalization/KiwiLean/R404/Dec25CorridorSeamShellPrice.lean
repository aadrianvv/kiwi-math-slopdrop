import KiwiLean.R404.Dec25CorridorSeamObstruction
import KiwiLean.R398.CardyBoxPower

/-! The two-rail reduction works simultaneously for the entire (even
infinite) family of terminal queries using the same rail buffers and
exceptional corners. Its actual critical error counts gates and corners,
not queries or ambient lattice sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Corridor ArmMenger MeasureTheory KiwiLean.R398.Arm
open scoped Classical BigOperators

theorem room_panel_of_shell {K:ℝ}
    (shell: ∀c:Site,∀r h:ℕ,1≤r → r≤h →
      (siteLaw critical).real {u | shellArms 2 u c r h}≤K*((r:ℝ)/h)^(5/4:ℝ)):
    ∃ C ξ:ℝ,0<C ∧ 0<ξ ∧
    ∀ {ι κ J:Type} [Fintype ι] [Fintype κ] {r h a H:ℕ} (_size:r+2≤h) (_small:20≤a) (_wide:a≤H)
      (c:ι→Site) (s:ι→Bool) (k:κ→Site) {lo hi:ℤ} (_le:lo≤hi)
      (D P Q:J→Set Site) (b:J→Bool),
      (∀j i,boxAround (c i) (h+1) ⊆ D j) →
      (∀j e x,x∈D j → x.1=rail lo hi e →
        (∃i,s i=e ∧ x∈boxAround (c i) r) ∨ ∃v,x∈boxAround (k v) a) →
      (∀j,BankGap (P j) (Q j) (fun v=>boxAround (k v) H)) →
      (∀j,TerminalSafe (P j) (fun i=>boxAround (c i) r) (fun i=>boxAround (c i) (h+1))) →
      (∀j,TerminalSafe (Q j) (fun i=>boxAround (c i) r) (fun i=>boxAround (c i) (h+1))) →
      (∀i l,s l= !(s i) → Disjoint (boxAround (c l) r) (boxAround (c i) (h+1))) →
      (siteLaw critical).real {u | ∃j,
        let W:=D j∩openSites (sameColour (b j) u)
        ¬(across W (P j) (Q j) ↔ read (fun v=>W∩room lo hi v) (P j) (Q j) (fun i=>boxAround (c i) r) s)}
        ≤ (Fintype.card ι:ℝ)*(K*((((r+2:ℕ):ℝ))/h)^(5/4:ℝ))+(Fintype.card κ:ℝ)*(C*((a:ℝ)/H)^ξ) := by
  obtain ⟨ξ,C,xp,cp,corner⟩:=critical_boxArm_power
  refine ⟨C,ξ,cp,xp,?_⟩
  intro ι κ J _ _ r h a H size small wide c s k lo hi le D P Q b buf cover apart ps qs sep
  let G := fun i=>{u:Config|shellArms 2 u (c i) (r+2) h}
  let T := fun v=>BoxArm (k v) a H ∪ BoxArmBlack (k v) a H
  refine (measureReal_mono (s₂:=(⋃i,G i) ∪ ⋃v,T v) ?_).trans ((measureReal_union_le ..).trans ?_)
  ·
    rintro u ⟨j,no⟩
    by_contra absent
    have ag : ∀i,¬shellArms 2 u (c i) (r+2) h := fun i hh=>absent (.inl (mem_iUnion.mpr ⟨i,hh⟩))
    have at' : ∀v,u∉T v := fun v hh=>absent (.inr (mem_iUnion.mpr ⟨v,hh⟩))
    exact no (sparse_room_exact le u (b j) c s k size (buf j) (cover j) (apart j) (ps j) (qs j) sep ag at')
  apply add_le_add
  · apply (measureReal_iUnion_fintype_le ..).trans
    calc _ ≤ ∑ _i:ι, K*((((r+2:ℕ):ℝ))/h)^(5/4:ℝ) := Finset.sum_le_sum (fun i _=>shell (c i) (r+2) h (by omega) size)
         _ = _ := by simp
  · apply (measureReal_iUnion_fintype_le ..).trans
    calc _ ≤ ∑ _v:κ, C*((a:ℝ)/H)^ξ := Finset.sum_le_sum (fun v _=>corner (k v) a H small wide)
         _ = _ := by simp

#print axioms room_panel_of_shell
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


