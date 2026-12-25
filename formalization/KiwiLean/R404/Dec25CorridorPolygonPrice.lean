import KiwiLean.R404.Dec25CorridorPolygonWall
import KiwiLean.R404.Dec25CorridorWallPrice
import KiwiLean.R398.HalfRingBoxArm

/-! A common quantitative error for an arbitrary panel of polygonal
terminal queries, both original colors and all four face orientations.
Finite vertices cost a full-plane one-arm event. All new thin-strip/
wall errors are smaller than r/t per mesh patch by an arbitrary factor,
not merely O(r/t). This is why a line-length number of ports is safe. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory Shore KiwiLean.R398.Arm
open KiwiLean.R398 (flipColors)
open scoped Classical BigOperators

private def shot (u:Config)(b:Bool):Config := if b then u else flipColors u

theorem polygon_panel_price {ε:ℝ}(ep:0<ε):
    ∃ K N M:ℕ,1≤K ∧ 1≤N ∧ 1≤M ∧
     ∀ {r t v H:ℕ}(F:Finset PatchFace)(C:Finset Site){J:Type}
       (D P B A:J→Set Site)(color:J→Bool)(faces:J→Finset PatchFace)(vertices:J→Finset Site),
      (∀j,faces j⊆F) → (∀j,vertices j⊆C) →
      N≤r → K*(r+1)<t → 20≤v → M*v≤H → (∀j,B j⊆A j) →
      (∀j,∀x∈A j,x∈D j→x∈B j ∨ (∃c∈vertices j,x∈boxAround c v) ∨
       ∃f∈faces j,f.o x∈boxAround f.c r ∧ f.o x∈upperHalf f.c) →
      (∀j,∀f∈faces j,∀z∈boxAround f.c (t+2),z∈upperHalf f.c → f.o z∈D j) →
      (∀j,∀f∈faces j,∀z∈boxAround f.c (t+2),z.2=f.c.2 → f.o z∈B j) →
      (∀j,∀f∈faces j,∀a∈P j,f.o a∉boxAround f.c (t+2)) →
      (∀j,∀c∈vertices j,Disjoint (P j) (boxAround c H)) →
      (siteLaw critical).real {u | ∃j,
       ¬(across (D j∩{z|u z=color j}) (P j) (A j) ↔ across (D j∩{z|u z=color j}) (P j) (B j))}
      ≤ F.card*(ε*(r+1:ℕ)/t)+C.card*ε := by
  obtain ⟨K,kp,N,np,price⟩:=finite_wall_bound ep
  obtain ⟨M,mp,vert⟩:=critical_boxArm_small (ε/2) (by linarith)
  refine ⟨K,N,M,kp,np,mp,?_⟩
  intro r t v H F C J D P B A color faces vertices covF covC large scale v0 vH sub cover room bank far farv
  let μ:=siteLaw critical
  let wall (f:PatchFace):= orientConfig f.swap f.turn ⁻¹' eitherWallMiss f.c r t
  let bad (c:Site):= BoxArm c v H ∪ BoxArmBlack c v H
  have sm:r≤t:=(Nat.le_succ r).trans ((Nat.le_mul_of_pos_left (r+1) kp).trans scale.le)
  have incl: {u : Config|∃j,
       ¬(across (D j∩{z|u z=color j}) (P j) (A j) ↔ across (D j∩{z|u z=color j}) (P j) (B j))}
       ⊆ (⋃f∈F,wall f)∪(⋃c∈C,bad c):=by
    rintro u ⟨j,no⟩
    by_contra outside
    have ws (f:PatchFace)(hf:f∈faces j):¬wallMiss f.c r (t+1) (orientConfig f.swap f.turn (shot u (color j))):=by
      intro yes
      apply outside
      apply Or.inl
      apply mem_iUnion₂.mpr
      refine ⟨f,covF j hf,?_⟩
      cases h:color j
      · apply Or.inr
        change wallMiss f.c r (t+1) (orientConfig f.swap f.turn (flipColors u))
        simpa [shot,h] using yes
      apply Or.inl
      change wallMiss f.c r (t+1) (orientConfig f.swap f.turn u)
      simpa [shot,h] using yes
    have cs (c:Site)(hc:c∈vertices j):¬across (openSites (shot u (color j))) (boxAround c v) (boxAround c H)ᶜ:=by
      intro yes
      apply outside
      apply Or.inr
      apply mem_iUnion₂.mpr
      refine ⟨c,covC j hc,?_⟩
      cases h:color j
      · apply Or.inr
        change across (openSites (flipColors u)) (boxAround c v) (boxAround c H)ᶜ
        simpa [shot,h] using yes
      apply Or.inl
      change across (openSites u) (boxAround c v) (boxAround c H)ᶜ
      simpa [shot,h] using yes
    have ex:=polygon_bank_read (u:=shot u (color j)) sm (sub j)
      (cover j) (room j) (bank j) (far j) (farv j) ws cs
    have cols: openSites (shot u (color j))={z|u z=color j}:=by
      ext z
      cases color j <;> simp [shot,openSites,KiwiLean.R398.flipColors]
    exact no (by rw [cols] at ex;exact ex)
  have paywall (f:PatchFace): μ.real (wall f)≤ε*(r+1:ℕ)/t:=by
    have mp:=measurePreserving_orientConfig f.swap f.turn critical
    have rw':μ.real (wall f) ≤ μ.real (eitherWallMiss f.c r t):=by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      have lo:=Measure.le_map_apply (μ:=μ) mp.measurable.aemeasurable (eitherWallMiss f.c r t)
      simpa only [μ,mp.map_eq] using lo
    apply rw'.trans
    apply (le_div_iff₀ (show (0:ℝ)<t by exact_mod_cast (show 0<t by omega))).mpr
    have single:=price large scale {f.c}
    simpa only [Finset.mem_singleton,iUnion_iUnion_eq_left,Finset.card_singleton,Nat.cast_one,one_mul,mul_comm (t:ℝ)] using single
  refine (measureReal_mono incl).trans ((measureReal_union_le ..).trans (add_le_add ?_ ?_))
  · apply (measureReal_biUnion_finset_le F wall).trans
    calc _ ≤ ∑ _ ∈ F, ε*(r+1:ℕ)/t := Finset.sum_le_sum (fun f _=>paywall f)
         _ = _ := by simp
  · apply (measureReal_biUnion_finset_le C bad).trans
    have vc (c:Site):μ.real (bad c)≤ε:=by
      have p:=vert c v H v0 vH
      apply (measureReal_union_le ..).trans
      have q:μ.real (BoxArmBlack c v H)≤ε/2:=(flip_le _).trans p
      linarith only [p,q]
    calc _ ≤ ∑ _ ∈ C, ε := Finset.sum_le_sum (fun c _=>vc c)
         _ = _ := by simp

#print axioms polygon_panel_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


