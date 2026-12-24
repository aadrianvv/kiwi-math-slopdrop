import KiwiLean.R404.Dec23FixedDiskGuard
/-! Genuine finite, mesh-independent Cartesian terminal labels for every
scaled axial crop. Clamping is used for sites outside the observed frame
only; for every observed site the full ordinary floor-address is retained.
Thus without a random matching or a growing list of centers one gets the
same fixed locations in the signed and critical marginal limits. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology

abbrev CartesianDeck (m:ℕ):=Fin 2→Icc (-(m:ℤ)) (m:ℤ)

def deckIndex (m:ℕ)(R h:ℝ)(z:Site):CartesianDeck m:=fun i=>
  ⟨max (-(m:ℤ)) (min (m:ℤ) (scaledAddress R h z i)),le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩

def deckCenter {m:ℕ}(h:ℝ)(v:CartesianDeck m):PhysicalPlane:=
  cartesianTileCenter h (fun i=>(v i:ℤ))

theorem deckIndex_uncut {R h A:ℝ}(hp:0<h)(_A0:0≤A){m:ℕ}(size:A/(2*h)+1≤(m:ℝ))
    {z:Site}(inside:‖scaledEquilateral R z‖≤A):
    ∀i:Fin 2,(deckIndex m R h z i:ℤ)=scaledAddress R h z i:=by
  intro i
  let x:=(scaledEquilateral R z) i
  have pos:0<2*h:=by positivity
  have a:|x|≤A:=(show |x|≤‖scaledEquilateral R z‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (scaledEquilateral R z) i).trans inside
  have U: x/(2*h)≤A/(2*h):=div_le_div_of_nonneg_right (abs_le.mp a).2 pos.le
  have V: -(A/(2*h))≤x/(2*h):=by rw [←neg_div];exact div_le_div_of_nonneg_right (abs_le.mp a).1 pos.le
  have floor:(⌊x/(2*h)⌋:ℝ)≤x/(2*h):=Int.floor_le _
  have top:x/(2*h)<(⌊x/(2*h)⌋:ℝ)+1:=Int.lt_floor_add_one _
  have upper:⌊x/(2*h)⌋≤(m:ℤ):=by exact_mod_cast (show (⌊x/(2*h)⌋:ℝ)≤(m:ℝ) by linarith only [floor,U,size])
  have lower:-(m:ℤ)≤⌊x/(2*h)⌋:=by exact_mod_cast (show -(m:ℝ)≤(⌊x/(2*h)⌋:ℝ) by linarith only [top,V,size])
  change max (-(m:ℤ)) (min (m:ℤ) ⌊x/(2*h)⌋)=⌊x/(2*h)⌋
  rw [min_eq_right upper,max_eq_right lower]

theorem fixed_deck_contains_every_site {R h e A:ℝ}(hp:0<h)(he:2*h≤e)(A0:0≤A){m:ℕ}
    (size:A/(2*h)+1≤(m:ℝ)){z:Site}(obs:‖scaledEquilateral R z‖≤A):
     z∈locatedDisk R (deckCenter h (deckIndex m R h z)) e:=by
  have H:(fun i=>(deckIndex m R h z i:ℤ))=scaledAddress R h z:=funext (deckIndex_uncut hp A0 size obs)
  unfold deckCenter
  rw [H]
  exact center_closed_disk_cover R hp he z

theorem scaled_norm_of_lattice_radius {R:ℝ}(rp:0<R)(y:Site):
    ‖scaledEquilateral R y‖≤2*(latticeDist 0 y:ℝ)/R:=by
  rw [scaledEquilateral,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (euclideanRadius_le_two_latticeDist_zero _) rp.le

theorem finite_deck_in_axial_frame {A h:ℝ}(A0:0≤A)(hp:0<h):
    ∃m:ℕ,∀R:ℝ,0<R→∀e:ℝ,2*h≤e→∀z:Site,(latticeDist 0 z:ℝ)≤A*R→
      z∈locatedDisk R (deckCenter h (deckIndex m R h z)) e:=by
  refine ⟨⌈(2*A)/(2*h)+1⌉₊,?_⟩
  intro R rp e he z hz
  have norm:‖scaledEquilateral R z‖≤2*A:=(scaled_norm_of_lattice_radius rp z).trans
    ((div_le_iff₀ rp).mpr (by linarith only [hz]))
  exact fixed_deck_contains_every_site hp he (mul_nonneg (by norm_num) A0) (Nat.le_ceil _) norm

#print axioms deckIndex_uncut
#print axioms finite_deck_in_axial_frame
end KiwiLean.R404.Triangular.RecordCross
end
