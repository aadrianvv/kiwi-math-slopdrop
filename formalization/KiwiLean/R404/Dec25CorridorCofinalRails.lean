import KiwiLean.R404.Dec25CorridorRailGeometry
import KiwiLean.R404.Dec25CorridorMiddlePadding

/-! Two approximately trisection rails can always be selected away from
all original polygon/port edges and any exceptional set of regularization
parameters. Their positive clearances survive moving lattice rounding.
Thus each child has strictly less than three quarters of its parent's width. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Filter
open scoped Classical Topology

private theorem finite_margin (T:Finset ℝ) (g:ℝ→ℝ) (p:∀x∈T,0<g x) :
    ∃a:ℝ,0<a ∧ ∀x∈T,a<g x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert x T hx ih =>
    obtain ⟨a,pos,old⟩:=ih (fun v hv=>p v (Finset.mem_insert_of_mem hv))
    have top:=p x (Finset.mem_insert_self _ _)
    refine ⟨min a (g x/2),lt_min pos (by positivity),?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|prior
    · exact (min_le_right ..).trans_lt (by linarith)
    · exact (min_le_left ..).trans_lt (old _ prior)

theorem choose_rails {a b:ℝ}(gap:a<b)(X:Finset ℝ)(S:Set ℝ)(small:S.Countable) :
    ∃l h δ:ℝ, a+(b-a)/4<l ∧ l<a+(b-a)/3 ∧ a+2*(b-a)/3<h ∧ h<a+3*(b-a)/4 ∧
      l∉S ∧ h∉S ∧ 0<δ ∧ 4*δ<h-l ∧
      (∀ x∈X,3*δ< |l-x| ∧ 3*δ< |h-x|) := by
  let T:=S∪(X:Set ℝ)
  have count:T.Countable:=small.union X.finite_toSet.countable
  obtain ⟨l,hl,ll⟩:=(count.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show a+(b-a)/4<a+(b-a)/3 by linarith))
  obtain ⟨h,hh,rr⟩:=(count.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show a+2*(b-a)/3<a+3*(b-a)/4 by linarith))
  have hl' : l∉T:=hl
  have hh' : h∉T:=hh
  obtain ⟨d,pos,away⟩:=finite_margin X (fun x=>min |l-x| |h-x|) (by
    intro x hx
    apply lt_min <;> apply abs_pos.mpr <;> apply sub_ne_zero.mpr
    · intro eq;exact hl' (Or.inr (by rw [eq]; exact Finset.mem_coe.mpr hx))
    · intro eq;exact hh' (Or.inr (by rw [eq]; exact Finset.mem_coe.mpr hx)))
  have delta:0<h-l:=by obtain ⟨_,u⟩:=ll;obtain ⟨v,_⟩:=rr;linarith
  let η:=min (d/4) ((h-l)/8)
  have one:η≤d/4:=min_le_left ..
  have two:η≤(h-l)/8:=min_le_right ..
  refine ⟨l,h,η,ll.1,ll.2,rr.1,rr.2,(fun q=>hl' (.inl q)),(fun q=>hh' (.inl q)),
    lt_min (by positivity) (by positivity),by linarith,?_⟩
  intro x hx
  have v:=lt_min_iff.mp (away x hx)
  constructor <;> linarith only [v.1,v.2,one,pos]

theorem off_levels_cofinally {I:Type*} [Fintype I]
    (R:ℕ→ℝ) (rp:∀n,0<R n) (x:ℕ→I→ℤ) (v:I→ℝ)
    (levels:∀i,Tendsto (fun n=>(x n i:ℝ)/R n) atTop (𝓝 (v i)))
    (c:ℕ→ℤ) (rail:ℝ) (cg:Tendsto (fun n=>(c n:ℝ)/R n) atTop (𝓝 rail))
    (w:ℕ→ℕ) (δ:ℝ) (wg:Tendsto (fun n=>(w n:ℝ)/R n) atTop (𝓝 δ))
    (clear:∀i,δ< |rail-v i|) :
    ∀ᶠ n in atTop,offLevels (Finset.univ.image (x n)) (c n) (w n) := by
  have one(i:I):∀ᶠ n in atTop,x n i<c n-(w n:ℤ) ∨ c n+(w n:ℤ)<x n i := by
    rcases lt_abs.mp (clear i) with left|right
    · have h:v i<rail-δ:=by linarith
      filter_upwards [(levels i).eventually_lt (cg.sub wg) h] with n near
      left
      change ((x n i:ℤ):ℝ)/R n < (c n:ℝ)/R n-(w n:ℝ)/R n at near
      rw [←sub_div,div_lt_div_iff_of_pos_right (rp n)] at near
      exact_mod_cast near
    · have h:rail+δ<v i:=by linarith
      filter_upwards [(cg.add wg).eventually_lt (levels i) h] with n near
      right
      change (c n:ℝ)/R n+(w n:ℝ)/R n < (x n i:ℝ)/R n at near
      rw [←add_div,div_lt_div_iff_of_pos_right (rp n)] at near
      exact_mod_cast near
  filter_upwards [Filter.eventually_all.mpr one] with n cases
  intro j hj
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj
  exact cases i

#print axioms choose_rails
#print axioms off_levels_cofinally
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
