import KiwiLean.R404.PivotalLanding
import KiwiLean.R404.Dec23ClosedSquareHex

/-! # Continuous interpolation between four marked sides

A convex combination of two unit vectors with arguments differing by
one turn times the horizontal coordinate fills the square continuously.
On all four sides it traces exactly the prescribed boundary arcs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
open scoped Topology unitInterval

namespace Square
open KiwiLean.R404.SquareDuality
variable {V : Set Site} (D : Pointed V)

def mix (a b t : ℝ) := (1-t)*a+t*b

theorem mix_in {a b : ℝ} (le : a ≤ b) (t : squareI) : mix a b t ∈ Icc a b := by
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left le t.2.1]
  linarith only [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr t.2.2)]

def phase (a b c d : ℝ) (u : board) :=
  mix (mix a b u.2) (mix (d-2*π) (c-2*π) u.2) u.1

def canvas (a b c d : ℝ) (u : board) :=
  (1-(u.2:ℝ)) • arrow D (phase a b c d u) +
    (u.2:ℝ) • arrow D (phase a b c d u + (u.1:ℝ)*(2*π))

variable (a b c d : ℝ)

theorem canvas_cont : Continuous (canvas D a b c d) := by
  have ar : Continuous (arrow D) := (continuous_circleMap 0 1).const_mul D.d
  have p : Continuous (phase a b c d) := by unfold phase mix;fun_prop
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    (ar.comp p)).add ((continuous_subtype_val.comp continuous_snd).smul
    (ar.comp (p.add ((continuous_subtype_val.comp continuous_fst).mul continuous_const))))

theorem canvas_bound (u : board) : canvas D a b c d u ∈ closedBall (0:ℂ) 1 := by
  rw [mem_closedBall,dist_zero_right,canvas]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,arrow_norm,arrow_norm,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr u.2.2.2),abs_of_nonneg u.2.2.1]
  linarith

def draw := D.map ∘ canvas D a b c d

theorem draw_cont : Continuous (draw D a b c d) := by
  have reg := D.regular.2
  rw [closure_ball _ one_ne_zero] at reg
  exact reg.comp_continuous (canvas_cont D a b c d) (canvas_bound D a b c d)

theorem draw_left (ab : a ≤ b) {u : board} (hu : u ∈ edge false 0) :
    draw D a b c d u ∈ D.edge '' Icc a b := by
  have x : (u.1:ℝ) = 0 := congrArg Subtype.val (show u.1 = (0:squareI) from hu)
  refine ⟨_,mix_in ab u.2,?_⟩
  simp only [draw,Function.comp_apply,canvas,phase,mix,x,zero_mul,sub_zero,add_zero,one_mul,
    ← add_smul,sub_add_cancel,one_smul]
  rfl

theorem draw_right (cd : c ≤ d) {u : board} (hu : u ∈ edge false 1) :
    draw D a b c d u ∈ D.edge '' Icc c d := by
  have x : (u.1:ℝ) = 1 := congrArg Subtype.val (show u.1 = (1:squareI) from hu)
  have w : (1-(u.2:ℝ)) ∈ squareI := ⟨sub_nonneg.mpr u.2.2.2,sub_le_self _ u.2.2.1⟩
  have eq : phase a b c d u + 2*π = mix c d (1-(u.2:ℝ)) := by unfold phase mix;rw [x];ring
  have e : arrow D (phase a b c d u) = arrow D (mix c d (1-(u.2:ℝ))) := by
    rw [← eq,arrow,arrow,periodic]
  refine ⟨_,mix_in cd ⟨_,w⟩,?_⟩
  rw [draw,Function.comp_apply,canvas,x,one_mul,eq,e,← add_smul,sub_add_cancel,one_smul]
  rfl

theorem draw_bottom (da : d ≤ a+2*π) {u : board} (hu : u ∈ edge true 0) :
    draw D a b c d u ∈ D.edge '' Icc d (a+2*π) := by
  have y : (u.2:ℝ) = 0 := congrArg Subtype.val (show u.2 = (0:squareI) from hu)
  have w : (1-(u.1:ℝ)) ∈ squareI := ⟨sub_nonneg.mpr u.1.2.2,sub_le_self _ u.1.2.1⟩
  have eq : phase a b c d u + 2*π = mix d (a+2*π) (1-(u.1:ℝ)) := by unfold phase mix;rw [y];ring
  refine ⟨_,mix_in da ⟨_,w⟩,?_⟩
  rw [draw,Function.comp_apply,canvas,y,zero_smul,add_zero,sub_zero,one_smul]
  change D.edge (mix d (a+2*π) (1-(u.1:ℝ))) = D.edge (phase a b c d u)
  rw [← eq,D.edge_periodic]

theorem draw_top (bc : b ≤ c) {u : board} (hu : u ∈ edge true 1) :
    draw D a b c d u ∈ D.edge '' Icc b c := by
  have y : (u.2:ℝ) = 1 := congrArg Subtype.val (show u.2 = (1:squareI) from hu)
  have eq : phase a b c d u + (u.1:ℝ)*(2*π) = mix b c u.1 := by unfold phase mix;rw [y];ring
  refine ⟨_,mix_in bc u.1,?_⟩
  rw [draw,Function.comp_apply,canvas,y,sub_self,zero_smul,zero_add,one_smul,eq]
  rfl

end Square
#print axioms Square.draw_top
end KiwiLean.R404.Triangular.PivotalAngle
