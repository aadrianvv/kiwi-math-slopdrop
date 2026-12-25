import KiwiLean.R404.RingBankFootprint
import KiwiLean.R398.PeelChord
/-! # Exact localization of the sites lost by eroding exposed banks -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric Real Cardy Boundary KiwiLean.R404.Triangular

def tipDist {V : Set Site} (D : Pointed V) (t : ℝ) (x : Site) :=
  dist (D.relative (center x)) (direction t)

theorem bank_center_near {V : Set Site} (D : Pointed V) {a b e : ℝ}
    (mesh : D.Mesh e) {x : Site} (h : x ∈ D.openArcBank a b) :
    ∃ t ∈ Ioo a b, D.tipDist t x ≤ e := by
  obtain ⟨y,edge,tag⟩ := h
  let t := D.offset (middle x y)
  refine ⟨t,tag,?_⟩
  have p := mesh x edge.inside _ (center_tile _) _ (middle_tile edge.adj)
  change dist (D.relative (center x)) (direction t) ≤ e
  rw [← D.relative_edge t,D.edge_offset edge.mem,D.relative_dist]
  exact p

theorem bank_trim_sub {V : Set Site} (D : Pointed V) (a b : ℝ) {h : ℝ} (hp : 0≤h) :
    D.openArcBank (a+h) (b-h) ⊆ D.openArcBank a b := by
  rintro x ⟨y,edge,lo,hi⟩
  exact ⟨y,edge,by linarith only [lo,hp],by linarith only [hi,hp]⟩

theorem bank_lost_at_tip {V : Set Site} (D : Pointed V) {a b h e : ℝ} (mesh : D.Mesh e)
    {x : Site} (full : x ∈ D.openArcBank a b) (miss : x ∉ D.openArcBank (a+h) (b-h)) :
    D.tipDist a x ≤ e+h ∨ D.tipDist b x ≤ e+h := by
  obtain ⟨y,edge,lo,hi⟩ := full
  let t := D.offset (middle x y)
  have near : D.tipDist t x ≤ e := by
    change dist (D.relative (center x)) (direction t) ≤ e
    rw [← D.relative_edge t,D.edge_offset edge.mem,D.relative_dist]
    exact mesh x edge.inside _ (center_tile _) _ (middle_tile edge.adj)
  have short (q : ℝ) (diff : |t-q|≤h) : D.tipDist q x ≤ e+h :=
    (dist_triangle _ (direction t) _).trans (add_le_add near ((Boundary.upper _ _).trans diff))
  by_cases left : a+h < t
  · have right : b-h ≤ t := le_of_not_gt fun lt => miss ⟨y,edge,left,lt⟩
    exact .inr (short b (by rw [abs_of_nonpos (sub_nonpos.mpr hi.le)]; linarith only [right]))
  exact .inl (short a (by rw [abs_of_nonneg (sub_nonneg.mpr lo.le)]; linarith only [le_of_not_gt left]))

theorem opposite_bank_far {V : Set Site} (D : Pointed V) {a b e d t : ℝ}
    (mesh : D.Mesh e) (far : ∀ q ∈ Ioo a b, d ≤ dist (direction q) (direction t))
    {x : Site} (bank : x∈D.openArcBank a b) : d-e ≤ D.tipDist t x := by
  obtain ⟨q,hq,near⟩ := D.bank_center_near mesh bank
  have cmp := dist_triangle (direction q) (D.relative (center x)) (direction t)
  rw [dist_comm (direction q) (D.relative (center x))] at cmp
  change dist (D.relative (center x)) (direction q) ≤ e at near
  exact sub_le_iff_le_add'.mpr <| (far q hq).trans (cmp.trans (add_le_add near le_rfl))

#print axioms bank_lost_at_tip
#print axioms opposite_bank_far
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
