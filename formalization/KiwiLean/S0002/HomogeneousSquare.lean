import KiwiLean.S0002.HomogeneousCell
import KiwiLean.S0002.HomogeneousPacked0
import KiwiLean.S0002.HomogeneousPacked1
import KiwiLean.S0002.HomogeneousPacked2
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Covers the actual closed parameter square by three rectangles. The only
numerical inputs are the exact packed table identities. -/
namespace KiwiLean.S0002.HomogeneousSquare
open DensePolyCertificate HomogeneousInput HomogeneousBridge HomogeneousCell
noncomputable section

def xNormal (u v : ℝ) : ℝ := 1-u/2-(2/3)*(1-u)*v
def yNormal (u v : ℝ) : ℝ := u/2+(1/3)*(1-u)*v
def zNormal (u v : ℝ) : ℝ := (1/3)*(1-u)*v

def squareValue (u v : ℝ) : ℝ := normalizedSum
  (rad (xNormal u v) (yNormal u v) (zNormal u v))
  (triple (xNormal u v) (yNormal u v) (zNormal u v)) terms

private lemma eval_XYZ0 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
  evalPoly x y X0/(24*evalPoly x y L)=xNormal (x/(1+x)/2) (y/(1+y)/2) ∧
  evalPoly x y Y0/(24*evalPoly x y L)=yNormal (x/(1+x)/2) (y/(1+y)/2) ∧
  evalPoly x y Z0/(24*evalPoly x y L)=zNormal (x/(1+x)/2) (y/(1+y)/2) := by
  have hx' : 1+x≠0 := by positivity
  have hy' : 1+y≠0 := by positivity
  rw [eval_L]
  simp [X0,Y0,Z0,evalPoly,evalRow,xNormal,yNormal,zNormal]
  refine ⟨?_,?_,?_⟩ <;> field_simp [hx',hy'] <;> ring

private lemma eval_XYZ1 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
  evalPoly x y X1/(24*evalPoly x y L)=xNormal (x/(1+x)/2) ((1+y/(1+y))/2) ∧
  evalPoly x y Y1/(24*evalPoly x y L)=yNormal (x/(1+x)/2) ((1+y/(1+y))/2) ∧
  evalPoly x y Z1/(24*evalPoly x y L)=zNormal (x/(1+x)/2) ((1+y/(1+y))/2) := by
  have hx' : 1+x≠0 := by positivity
  have hy' : 1+y≠0 := by positivity
  rw [eval_L]
  simp [X1,Y1,Z1,evalPoly,evalRow,xNormal,yNormal,zNormal]
  refine ⟨?_,?_,?_⟩ <;> field_simp [hx',hy'] <;> ring

private lemma eval_XYZ2 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
  evalPoly x y X2/(24*evalPoly x y L)=xNormal ((1+x/(1+x))/2) (y/(1+y)) ∧
  evalPoly x y Y2/(24*evalPoly x y L)=yNormal ((1+x/(1+x))/2) (y/(1+y)) ∧
  evalPoly x y Z2/(24*evalPoly x y L)=zNormal ((1+x/(1+x))/2) (y/(1+y)) := by
  have hx' : 1+x≠0 := by positivity
  have hy' : 1+y≠0 := by positivity
  rw [eval_L]
  simp [X2,Y2,Z2,evalPoly,evalRow,xNormal,yNormal,zNormal]
  refine ⟨?_,?_,?_⟩ <;> field_simp [hx',hy'] <;> ring

lemma terms_valid : valid terms = true := by decide +kernel

theorem chart0 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : 0≤squareValue (x/(1+x)/2) (y/(1+y)/2) := by
  obtain ⟨hX,hY,hZ⟩ := eval_XYZ0 x y hx hy
  have H := cell_normalized_nonneg_of_eval hx hy X0 Y0 Z0 terms_valid (HomogeneousPacked0.cert_eval_nonneg hx hy)
  dsimp at H
  simpa only [squareValue,hX,hY,hZ] using H

theorem chart1 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : 0≤squareValue (x/(1+x)/2) ((1+y/(1+y))/2) := by
  obtain ⟨hX,hY,hZ⟩ := eval_XYZ1 x y hx hy
  have H := cell_normalized_nonneg_of_eval hx hy X1 Y1 Z1 terms_valid (HomogeneousPacked1.cert_eval_nonneg hx hy)
  dsimp at H
  simpa only [squareValue,hX,hY,hZ] using H

theorem chart2 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : 0≤squareValue ((1+x/(1+x))/2) (y/(1+y)) := by
  obtain ⟨hX,hY,hZ⟩ := eval_XYZ2 x y hx hy
  have H := cell_normalized_nonneg_of_eval hx hy X2 Y2 Z2 terms_valid (HomogeneousPacked2.cert_eval_nonneg hx hy)
  dsimp at H
  simpa only [squareValue,hX,hY,hZ] using H

private lemma ratio_inverse {s : ℝ} (hs : 0≤s) (hs' : s<1) :
    ∃ x : ℝ, 0≤x ∧ x/(1+x)=s := by
  refine ⟨s/(1-s),div_nonneg hs (by linarith),?_⟩
  have hn : 1-s≠0 := by linarith
  field_simp [hn]
  ring

/-- Strictly below the upper coordinates in each box; lower edges are allowed. -/
theorem box0 {s t : ℝ} (hs : 0≤s) (hs' : s<1) (ht : 0≤t) (ht' : t<1) :
    0≤squareValue (s/2) (t/2) := by
  obtain ⟨x,hx,rfl⟩ := ratio_inverse hs hs'
  obtain ⟨y,hy,rfl⟩ := ratio_inverse ht ht'
  exact chart0 x y hx hy

theorem box1 {s t : ℝ} (hs : 0≤s) (hs' : s<1) (ht : 0≤t) (ht' : t<1) :
    0≤squareValue (s/2) ((1+t)/2) := by
  obtain ⟨x,hx,rfl⟩ := ratio_inverse hs hs'
  obtain ⟨y,hy,rfl⟩ := ratio_inverse ht ht'
  exact chart1 x y hx hy

theorem box2 {s t : ℝ} (hs : 0≤s) (hs' : s<1) (ht : 0≤t) (ht' : t<1) :
    0≤squareValue ((1+s)/2) t := by
  obtain ⟨x,hx,rfl⟩ := ratio_inverse hs hs'
  obtain ⟨y,hy,rfl⟩ := ratio_inverse ht ht'
  exact chart2 x y hx hy


lemma continuous_normalized {β : Type*} [TopologicalSpace β] {r t : β → ℝ}
    (hr : Continuous r) (ht : Continuous t) (ts : List Term) :
    Continuous (fun x => normalizedSum (r x) (t x) ts) := by
  induction ts with
  | nil => exact continuous_const
  | cons p ts ih =>
    obtain ⟨i,j,a⟩ := p
    simp only [normalizedSum]
    fun_prop

lemma continuous_square : Continuous (fun p : ℝ×ℝ => squareValue p.1 p.2) := by
  unfold squareValue
  apply continuous_normalized <;> simp only [rad,triple,xNormal,yNormal,zNormal] <;> fun_prop

/-- Boundary points belong to the closure of the half-open parameter square. -/
lemma close_box (F : ℝ×ℝ → ℝ) (hF : Continuous F)
    (h : ∀ s t : ℝ, 0≤s → s<1 → 0≤t → t<1 → 0≤F (s,t))
    {s t : ℝ} (hs : 0≤s) (hs' : s≤1) (ht : 0≤t) (ht' : t≤1) : 0≤F (s,t) := by
  let S : Set (ℝ×ℝ) := Set.Ico 0 1 ×ˢ Set.Ico 0 1
  have hclosed : IsClosed {p : ℝ×ℝ | 0≤F p} := isClosed_le continuous_const hF
  have hsub : S ⊆ {p : ℝ×ℝ | 0≤F p} := by
    rintro ⟨u,v⟩ hp
    exact h u v hp.1.1 hp.1.2 hp.2.1 hp.2.2
  apply closure_minimal hsub hclosed
  change (s,t) ∈ closure (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1)
  rw [closure_prod_eq,closure_Ico (by norm_num : (0:ℝ)≠1)]
  exact ⟨⟨hs,hs'⟩,⟨ht,ht'⟩⟩

lemma closed0 {s t : ℝ} (hs : 0≤s) (hs' : s≤1) (ht : 0≤t) (ht' : t≤1) :
    0≤squareValue (s/2) (t/2) := by
  apply close_box (fun p : ℝ×ℝ => squareValue (p.1/2) (p.2/2)) _ (fun s t => box0) hs hs' ht ht'
  have H : Continuous (fun p : ℝ×ℝ => (p.1/2,p.2/2)) := by fun_prop
  have E : (fun p : ℝ×ℝ => squareValue (p.1/2) (p.2/2)) = (fun p : ℝ×ℝ => squareValue p.1 p.2) ∘ (fun p : ℝ×ℝ => (p.1/2,p.2/2)) := rfl
  rw [E]
  exact continuous_square.comp H

lemma closed1 {s t : ℝ} (hs : 0≤s) (hs' : s≤1) (ht : 0≤t) (ht' : t≤1) :
    0≤squareValue (s/2) ((1+t)/2) := by
  apply close_box (fun p : ℝ×ℝ => squareValue (p.1/2) ((1+p.2)/2)) _ (fun s t => box1) hs hs' ht ht'
  have H : Continuous (fun p : ℝ×ℝ => (p.1/2,(1+p.2)/2)) := by fun_prop
  have E : (fun p : ℝ×ℝ => squareValue (p.1/2) ((1+p.2)/2)) = (fun p : ℝ×ℝ => squareValue p.1 p.2) ∘ (fun p : ℝ×ℝ => (p.1/2,(1+p.2)/2)) := rfl
  rw [E]
  exact continuous_square.comp H

lemma closed2 {s t : ℝ} (hs : 0≤s) (hs' : s≤1) (ht : 0≤t) (ht' : t≤1) :
    0≤squareValue ((1+s)/2) t := by
  apply close_box (fun p : ℝ×ℝ => squareValue ((1+p.1)/2) p.2) _ (fun s t => box2) hs hs' ht ht'
  have H : Continuous (fun p : ℝ×ℝ => ((1+p.1)/2,p.2)) := by fun_prop
  have E : (fun p : ℝ×ℝ => squareValue ((1+p.1)/2) p.2) = (fun p : ℝ×ℝ => squareValue p.1 p.2) ∘ (fun p : ℝ×ℝ => ((1+p.1)/2,p.2)) := rfl
  rw [E]
  exact continuous_square.comp H

theorem whole_square {u v : ℝ} (hu : 0≤u) (hu' : u≤1) (hv : 0≤v) (hv' : v≤1) :
    0≤squareValue u v := by
  by_cases h : u≤1/2
  · by_cases h' : v≤1/2
    · have H := closed0 (s:=2*u) (t:=2*v) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show 2*u/2=u by ring,show 2*v/2=v by ring] at H
      exact H
    · have H := closed1 (s:=2*u) (t:=2*v-1) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show 2*u/2=u by ring,show (1+(2*v-1))/2=v by ring] at H
      exact H
  · have H := closed2 (s:=2*u-1) (t:=v) (by linarith) (by linarith) hv hv'
    rw [show (1+(2*u-1))/2=u by ring] at H
    exact H

/-- All ordered nonnegative squared normal coordinates occur in the square. -/
theorem ordered_wedge (X Y Z : ℝ) (hXY : Y≤X) (hYZ : Z≤Y) (hZ : 0≤Z)
    (hs : X+Y+Z=1) : ∃ u v : ℝ, 0≤u ∧ u≤1 ∧ 0≤v ∧ v≤1 ∧
      xNormal u v=X ∧ yNormal u v=Y ∧ zNormal u v=Z := by
  let u := 2*(Y-Z)
  have hu : 0≤u := by dsimp [u]; linarith
  have hu' : u≤1 := by dsimp [u]; linarith
  by_cases he : u=1
  · have hZ0 : Z=0 := by dsimp [u] at he; linarith
    refine ⟨u,0,hu,hu',by norm_num,by norm_num,?_⟩
    rw [he]
    norm_num [xNormal,yNormal,zNormal]
    dsimp [u] at he
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hden : 0<1-u := by exact lt_of_le_of_ne (by linarith) (by intro h;apply he;linarith)
    let v := 3*Z/(1-u)
    have hv : 0≤v := by dsimp [v]; positivity
    have hv' : v≤1 := by dsimp [v]; apply (div_le_iff₀ hden).2; dsimp [u]; linarith
    have hvEq : (1-u)*v=3*Z := by dsimp [v]; field_simp [hden.ne']
    refine ⟨u,v,hu,hu',hv,hv',?_⟩
    unfold xNormal yNormal zNormal
    refine ⟨?_,?_,?_⟩ <;> nlinarith [hvEq,show u=2*(Y-Z) from rfl]


lemma ordered_normal_nonneg (X Y Z : ℝ) (hXY : Y≤X) (hYZ : Z≤Y) (hZ : 0≤Z)
    (hs : X+Y+Z=1) : 0≤normalizedSum (rad X Y Z) (triple X Y Z) terms := by
  obtain ⟨u,v,hu,hu',hv,hv',hX,hY,hZ'⟩ := ordered_wedge X Y Z hXY hYZ hZ hs
  have H := whole_square hu hu' hv hv'
  simpa only [squareValue,hX,hY,hZ'] using H

/-- The arithmetic candidate depends symmetrically on the squared normal
coordinates, so the ordered wedge covers the entire sphere. -/
theorem normal_nonneg (X Y Z : ℝ) (hX : 0≤X) (hY : 0≤Y) (hZ : 0≤Z)
    (hs : X+Y+Z=1) : 0≤normalizedSum (rad X Y Z) (triple X Y Z) terms := by
  have perm (x y z : ℝ) (hyx : y≤x) (hzy : z≤y) (hz : 0≤z) (h : x+y+z=1)
      (hr : rad X Y Z=rad x y z) (ht : triple X Y Z=triple x y z) :
      0≤normalizedSum (rad X Y Z) (triple X Y Z) terms := by
    rw [hr,ht]
    exact ordered_normal_nonneg x y z hyx hzy hz h
  rcases le_total Y X with hYX|hXY
  · rcases le_total Z Y with hZY|hYZ
    · exact ordered_normal_nonneg X Y Z hYX hZY hZ hs
    · rcases le_total Z X with hZX|hXZ
      · exact perm X Z Y hZX hYZ hY (by linarith) (by unfold rad;ring) (by unfold triple;ring)
      · exact perm Z X Y hXZ hYX hY (by linarith) (by unfold rad;ring) (by unfold triple;ring)
  · rcases le_total Z X with hZX|hXZ
    · exact perm Y X Z hXY hZX hZ (by linarith) (by unfold rad;ring) (by unfold triple;ring)
    · rcases le_total Z Y with hZY|hYZ
      · exact perm Y Z X hZY hXZ hX (by linarith) (by unfold rad;ring) (by unfold triple;ring)
      · exact perm Z Y X hYZ hXY hX (by linarith) (by unfold rad;ring) (by unfold triple;ring)

def candidate (r t : ℝ) : ℝ := 1/6+normalizedSum r t terms/(denominator:ℝ)

theorem candidate_ge_one_sixth (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    1/6≤candidate (rad (x^2) (y^2) (z^2)) (triple (x^2) (y^2) (z^2)) := by
  have H := normal_nonneg (x^2) (y^2) (z^2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) h
  have hD : 0<(denominator:ℝ) := by norm_num [denominator]
  unfold candidate
  linarith [div_nonneg H hD.le]

end
end KiwiLean.S0002.HomogeneousSquare
