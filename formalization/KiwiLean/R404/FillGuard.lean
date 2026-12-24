import KiwiLean.R404.FillArms

/-! # A masked crossing survives a change of filling with arbitrary slack -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}
open GPSQuad Metric Snapshot
open scoped Topology

theorem Move.detour (H : Move i r s u v) {R ρ : ℝ} (rp : 0 < R) (pos : 0 < ρ)
    (Q : Quad Plane)
    (sep : Disjoint (thickening ρ (side Q false)) (thickening ρ (side Q true)))
    (fine : (4/3 + 2*((s+r:ℕ):ℝ))/R < ρ/2)
    {m : ℕ} (single : ∀ z ∈ boxAround i s, cell m z = cell m i)
    {B : Finset Site} (cross : crossed (region R (mask m B u)) Q) :
    almostCrossed (region R (mask m B v)) ρ Q := by
  let L := around rp Q
  have thin : (4/3:ℝ)/R < ρ := by
    rw [div_lt_iff₀ rp] at fine ⊢
    linarith only [fine,mul_pos pos rp,Nat.cast_nonneg (α:=ℝ) (s+r)]
  have out (z : Site) (hz : z ∉ boxAround i r) : mask m B u z = mask m B v z := by
    simp only [mask,H.same hz]
  by_cases touch : ∃ z ∈ L, mask m B u z ≠ mask m B v z ∧ ¬tile R z ⊆ collar Q ρ
  · obtain ⟨z,hz,ne,unc⟩ := touch
    have d : latticeDist i z ≤ r := not_not.mp fun h => ne (out z h)
    have wide := H.wide
    have active : cell m i ∉ B := by
      intro bad
      exact ne (by simp [mask,single z (show latticeDist i z ≤ s by omega),bad])
    obtain ⟨enough,away⟩ := protected_box rp hz unc fine
    have sub : boxAround i s ⊆ boxAround z (s+r) := by
      intro w hw
      have b : latticeDist i w ≤ s := hw
      have h := latticeDist_triangle z i w
      rw [latticeDist_comm z i] at h
      change latticeDist z w ≤ s+r
      omega
    let D (w : Config) := openSites (mask m B w) ∩ frame R ρ Q
    have local_eq (w : Config) (l : Site) (hl : l ∈ boxAround i s) :
        l ∈ D w ↔ w l = true := by
      simp only [D,mem_inter_iff,openSites,mem_ofPred_eq,mask,single l hl,ite_eq_right active,
        enough (sub hl),and_true]
    obtain ⟨x,hx,y,hy,path⟩ := discrete_of_crossed rp thin Q _ cross
    have off := disjoint_left.mp (away.mono_left sub)
    have xf : s ≤ latticeDist i x := le_of_not_gt fun h => off h.le (Or.inl hx)
    have yf : s ≤ latticeDist i y := le_of_not_gt fun h => off h.le (Or.inr hy)
    have outside (l) (hl : l ∉ boxAround i r) : l∈D u ↔ l∈D v := by
      simp only [D,mem_inter_iff,openSites,mem_ofPred_eq,out l hl]
    have pt := (H.walk outside (local_eq u) (local_eq v) xf yf).mp path
    exact tube_trim pos sep sdiff_subset (tube_of_discrete rp Q _ ⟨x,hx,y,hy,pt⟩)
  let w : Config := fun l => if l ∈ L then mask m B u l else false
  have first : crossed (region R w) Q := by
    refine (GPSQuad.tile_reads Q ?_).mp cross
    intro l hl
    have inL : l ∈ L := by simpa only [L,around,Set.Finite.mem_toFinset] using hl
    simp [w,inL]
  apply tube_trim pos sep _ (tube_of_discrete rp Q _ (discrete_of_crossed rp thin Q _ first))
  rintro p ⟨hit,nc⟩
  obtain ⟨z,op,pt⟩ := mem_iUnion₂.mp hit
  change w z = true at op
  by_cases hz : z ∈ L
  · have eq : mask m B u z = mask m B v z := by
      by_contra ne
      exact touch ⟨z,hz,ne,fun h => nc (h pt)⟩
    exact mem_iUnion₂.mpr ⟨z,by simpa only [openSites,mem_ofPred,w,ite_eq_left hz,eq] using op,pt⟩
  simp [w,hz] at op

theorem robust_move (S : Finset Index) {x y : ℝ} (xp : 0 < x) (xy : x < y) (y1 : y < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {i : Site} {r s : ℕ} {u v : Config} {γ : ℝ} {a : ℕ} {B : Finset Site},
      Move i r s u v → (4/3 + 2*((s+r:ℕ):ℝ))/meshRadius a < ρ/2 →
      (∀ z ∈ boxAround i s, cell ⌊γ*meshRadius a⌋₊ z = cell ⌊γ*meshRadius a⌋₊ i) →
      u ∈ guard S B γ x a → v ∈ guard S B γ y a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,fun _ _ _ _ _ mem => (Finset.notMem_empty _ mem).elim⟩
  | @insert j S _ ih =>
    obtain ⟨c,cp,ind⟩ := ih
    obtain ⟨a,ap,ctl⟩ := Robust.almost_controls (easier j xp xy y1)
    obtain ⟨b,bp,sep⟩ := side_radii (pad x j)
    let ρ := min c (min a b)
    have ra : ρ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    have rb : ρ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
    have pos : 0 < ρ := lt_min cp (lt_min ap bp)
    refine ⟨ρ,pos,?_⟩
    intro i r s u v γ n B H fine single cross k hk
    rcases Finset.mem_insert.mp hk with rfl|hs
    · have h := H.detour (mesh_pos n) pos _
        (sep.mono (thickening_mono rb _) (thickening_mono rb _)) fine single
        (cross k (Finset.mem_insert_self _ _))
      obtain ⟨K,hK,conn,inK,⟨z,hz,left⟩,w,hw,right⟩ := h
      exact ctl _ ⟨K,hK,conn,inK.trans (inter_subset_inter (thickening_mono ra _) Subset.rfl),
        ⟨z,hz,thickening_mono ra _ left⟩,w,hw,thickening_mono ra _ right⟩
    · exact ind (γ:=γ) (a:=n) (B:=B) H (fine.trans_le (by gcongr; exact min_le_left _ _))
        single (fun l hl => cross l (Finset.mem_insert_of_mem hl)) k hs

theorem Change.detour (H : Change i r s u v) {R ρ : ℝ} (rp : 0 < R) (pos : 0 < ρ)
    (Q : Quad Plane)
    (sep : Disjoint (thickening ρ (side Q false)) (thickening ρ (side Q true)))
    (fine : (4/3 + 2*((s+r:ℕ):ℝ))/R < ρ/2)
    {m : ℕ} (single : ∀ z ∈ boxAround i s, cell m z = cell m i)
    {B : Finset Site} (cross : crossed (region R (mask m B u)) Q) :
    almostCrossed (region R (mask m B v)) ρ Q :=
  H.move.detour rp pos Q sep fine single cross

theorem robust (S : Finset Index) {x y : ℝ} (xp : 0 < x) (xy : x < y) (y1 : y < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {i : Site} {r s : ℕ} {u v : Config} {γ : ℝ} {a : ℕ} {B : Finset Site},
      Change i r s u v → (4/3 + 2*((s+r:ℕ):ℝ))/meshRadius a < ρ/2 →
      (∀ z ∈ boxAround i s, cell ⌊γ*meshRadius a⌋₊ z = cell ⌊γ*meshRadius a⌋₊ i) →
      u ∈ guard S B γ x a → v ∈ guard S B γ y a :=
  by
    obtain ⟨a,p,h⟩ := robust_move S xp xy y1
    exact ⟨a,p,fun H => h H.move⟩

#print axioms robust
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
