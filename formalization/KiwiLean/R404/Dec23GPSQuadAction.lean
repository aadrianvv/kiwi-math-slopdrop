import KiwiLean.R404.Dec23GPSStateAction
import KiwiLean.R404.Dec23GPSQuadPredecessors

/-! Geometric realization of the continuous hereditary state action:
pull back an entire global quad chart, including both marked sides.
Colored compact continua transform covariantly under every ambient
homeomorphism, and the geometric strict order is preserved exactly. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology
namespace KiwiLean.R404.GPSQuad
variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

def pullQuad (h : X ≃ₜ X) (q : Quad X) : Quad X :=
  {q with chart := h.trans q.chart}

theorem cancel_pull (h : X ≃ₜ X) (q : Quad X) : pullQuad h.symm (pullQuad h q) = q := by
  have E : h.symm.trans (h.trans q.chart) = q.chart := by
    apply Homeomorph.ext
    intro x
    change q.chart (h (h.symm x)) = _
    rw [h.apply_symm_apply]
  cases q with | mk ch l r w lr hw =>
    change h.symm.trans (h.trans ch) = ch at E
    simp only [pullQuad,E]

theorem continuous_pull [LocallyCompactSpace X] (h : P → X ≃ₜ X)
    (c : Continuous (fun v : P × X => h v.1 v.2)) (ci : Continuous (fun v : P × X => (h v.1).symm v.2)) :
    Continuous (fun z : P × Quad X => pullQuad (h z.1) z.2) := by
  let f (z : P × Quad X) : C(X,ℝ×ℝ) := ⟨(pullQuad (h z.1) z.2).chart,(pullQuad (h z.1) z.2).chart.continuous⟩
  let g (z : P × Quad X) : C(ℝ×ℝ,X) := ⟨(pullQuad (h z.1) z.2).chart.symm,(pullQuad (h z.1) z.2).chart.symm.continuous⟩
  have cf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f
    (continuous_chart.comp (continuous_fst.snd.prodMk (c.comp (continuous_fst.fst.prodMk continuous_snd))))
  have cg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (ci.comp (continuous_fst.fst.prodMk (continuous_invchart.comp (continuous_fst.snd.prodMk continuous_snd))))
  apply continuous_induced_rng.mpr
  change Continuous (fun z : P × Quad X => (f z,g z,z.2.left,z.2.right,z.2.halfWidth))
  exact cf.prodMk (cg.prodMk ((continuous_left.comp continuous_snd).prodMk
    ((continuous_right.comp continuous_snd).prodMk (continuous_width.comp continuous_snd))))

def quadAction [LocallyCompactSpace X] (h : X ≃ₜ X) : Quad X ≃ₜ Quad X where
  toFun := pullQuad h.symm
  invFun := pullQuad h
  left_inv := cancel_pull h.symm
  right_inv := cancel_pull h
  continuous_toFun := (continuous_pull (fun _ : Unit => h.symm) (h.symm.continuous.comp continuous_snd)
    (h.continuous.comp continuous_snd)).comp ((continuous_const (y:=())).prodMk continuous_id)
  continuous_invFun := (continuous_pull (fun _ : Unit => h) (h.continuous.comp continuous_snd)
    (h.symm.continuous.comp continuous_snd)).comp ((continuous_const (y:=())).prodMk continuous_id)

theorem robust_pull (h : X ≃ₜ X) {q Q : Quad X} (r : Robust q Q) : Robust (pullQuad h q) (pullQuad h Q) :=
  ⟨fun x hx => r.1 (h x) hx,fun x hx => r.2.1 (h x) hx,fun x hx => r.2.2 (h x) hx⟩

theorem crossed_image (h : X ≃ₜ X) {V : Set X} {q : Quad X} :
    crossed (h '' V) q ↔ crossed V (pullQuad h q) := by
  constructor
  · rintro ⟨K,kc,kn,sub,⟨x,hx,xs⟩,y,hy,ys⟩
    refine ⟨h.symm '' K,kc.image h.symm.continuous,kn.image _ h.symm.continuous.continuousOn,?_,?_,?_⟩
    · rintro _ ⟨u,hu,rfl⟩; obtain ⟨rect,z,zv,rfl⟩ := sub hu
      rw [h.symm_apply_apply]
      exact ⟨rect,zv⟩
    · exact ⟨h.symm x,mem_image_of_mem _ hx,by change h (h.symm x) ∈ side q false; rwa [h.apply_symm_apply]⟩
    · exact ⟨h.symm y,mem_image_of_mem _ hy,by change h (h.symm y) ∈ side q true; rwa [h.apply_symm_apply]⟩
  · rintro ⟨K,kc,kn,sub,⟨x,hx,xs⟩,y,hy,ys⟩
    exact ⟨h '' K,kc.image h.continuous,kn.image _ h.continuous.continuousOn,
      fun z ⟨u,hu,e⟩ => e ▸ ⟨(sub hu).1,mem_image_of_mem _ (sub hu).2⟩,
      ⟨h x,mem_image_of_mem _ hx,xs⟩,⟨h y,mem_image_of_mem _ hy,ys⟩⟩

#print axioms continuous_pull
#print axioms crossed_image
end KiwiLean.R404.GPSQuad
