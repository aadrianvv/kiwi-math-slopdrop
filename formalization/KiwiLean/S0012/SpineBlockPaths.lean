import KiwiLean.S0012.SpinePathTelescopes
import KiwiLean.S0012.SpineLinear
import Mathlib.Tactic

/-! Legal path splitting at an arbitrary block boundary. This applies to
path-dependent tests, not only to observables of a terminal subtree. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem level_add_paths (T : Tree) (n k : ℕ) :
    level T (n+k)=(level T n).biUnion fun v=>(level (below T v) k).image (fun u=>v++u) := by
  ext x
  simp only [mem_level,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · intro hx
    let v:=x.take n
    let u:=x.drop n
    have e : v++u=x := List.take_append_drop _ _
    have hl := (legal_append T v u).mp (e.symm ▸ hx.2)
    have hv : v.length=n := by simp [v,hx.1]
    have hu : u.length=k := by simp [u,hx.1]
    exact ⟨v,⟨hv,hl.1⟩,u,⟨hu,hl.2⟩,e⟩
  · rintro ⟨v,⟨hv,hlv⟩,u,⟨hu,hlu⟩,rfl⟩
    exact ⟨by simp [hv,hu],(legal_append T v u).mpr ⟨hlv,hlu⟩⟩

theorem sum_level_add_paths {A : Type*} [AddCommMonoid A] (T : Tree) (n k : ℕ)
    (f : Address→A) :
    ∑ v∈level T (n+k),f v = ∑ v∈level T n,∑ u∈level (below T v) k,f (v++u) := by
  rw [level_add_paths,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro v hv
    exact Finset.sum_image (fun _ _ _ _ h=>List.append_cancel_left h)
  · intro v hv z hz hne
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨u,_,e₁⟩:=Finset.mem_image.mp h₁
    obtain ⟨u',_,e₂⟩:=Finset.mem_image.mp h₂
    have E:=congrArg (List.take n) (e₁.trans e₂.symm)
    have hvn := (mem_level T n v).mp hv |>.1
    have hzn := (mem_level T n z).mp hz |>.1
    have ev : (v++u).take n=v := by rw [←hvn,List.take_append_length]
    have ez : (z++u').take n=z := by rw [←hzn,List.take_append_length]
    exact hne (ev.symm.trans (E.trans ez))

theorem spinePathMass_append (w : Tree→ℝ) (m : ℝ≥0∞) (T : Tree)
    (v u : Address) :
    spinePathMass w m T (v++u)=spinePathMass w m T v*spinePathMass w m (below T v) u := by
  induction v generalizing T with
  | nil => simp [spinePathMass]
  | cons i v ih =>
    simp only [List.cons_append,spinePathMass,ih,below_below]
    rw [mul_assoc]
    rfl

theorem spineAverage_ofReal_path (w g : Tree→ℝ) (m : ℝ) (hm : 0<m)
    (hWp : ∀ T,0≤w T) (hg : ∀ T,0≤g T)
    (T : Tree) (n : ℕ)
    (hP : ∀ v,Legal T v→0<w (below T v))
    (hSum : generationTestReal T n w=m^n*w T) :
    ENNReal.ofReal (spineAverageReal w g n T)=
      ∑ v∈level T n,spinePathMass w (ENNReal.ofReal m) T v*ENNReal.ofReal (g (below T v)) := by
  have ht : 0<w T := by simpa using hP [] (legal_nil T)
  unfold spineAverageReal
  rw [hSum,ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hm _) ht)]
  unfold generationTestReal
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _=>mul_nonneg (hWp _) (hg _)),ENNReal.div_eq_inv_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hvlen,hvlegal⟩:=(mem_level T n v).mp hv
  rw [spine_path_mass_telescopes w m hm T hP v hvlegal,hvlen,
    ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hm _) ht),ENNReal.ofReal_mul (hWp _),div_eq_mul_inv]
  ac_rfl

#print axioms level_add_paths
#print axioms sum_level_add_paths
#print axioms spinePathMass_append
#print axioms spineAverage_ofReal_path
end
end KiwiLean.S0012
