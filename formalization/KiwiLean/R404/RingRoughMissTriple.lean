import KiwiLean.R404.RingRoughTripleUniform

/-! A local failure to reach the wall produces three arms on the original
sample. Restricting the bright component to a buffer must not create
spurious dark witnesses. Each dark path is stopped before leaving it. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404 KiwiLean.R404.Triangular

theorem dark_arm_inside_buffer {V U : Set Site} {ℓ : Site → ℝ} {e r b : ℝ} {ω : Config}
    (step : ∀ i ∈ V, ∀ j ∈ V, adjacent i j → |ℓ j-ℓ i| ≤ 2*e)
    (tiny : 2*e ≤ b/2) (small : r ≤ b) (bp : 0 < b)
    (inside : U ⊆ V) (dark : ∀ z ∈ U, ℓ z ≤ b → ω z = false)
    {i a : Site} (near : ℓ i ≤ r) (far : b/8 ≤ ℓ a) (path : Walk U i a) :
    ColorForces U (flipColors ω) (arm V ℓ r (b/8)) := by
  intro ν same
  have sub : U ∩ {z | ℓ z ≤ b} ⊆ openSites ν ∩ V := by
    rintro z ⟨zu,low⟩
    refine ⟨?_,inside zu⟩
    change ν z = true
    rw [same zu]
    change (!(ω z)) = true
    rw [dark z zu low]
    decide
  rcases path.stay_or_first_exit (D:={z | ℓ z ≤ b}) (near.trans small) with
    stay | ⟨u,v,track,adj,vu,out⟩
  · exact ⟨i,a,near,far,stay.mono sub⟩
  have gap := (abs_le.mp (step u (inside (Walk.target_mem track).1) v (inside vu) adj)).2
  have high : b < ℓ v := lt_of_not_ge out
  exact ⟨i,u,near,by linarith only [gap,high,tiny,bp],track.mono sub⟩

theorem local_miss_forces_triple {V B : Set Site} (dom : Domain V)
    {ℓ : Site → ℝ} {h b e r : ℝ} (G : LinearWallData V B ℓ h (b/2) e)
    (bp : 0 < b) (ep : 0 ≤ e) (spare : h+3*e ≤ min r (b/8)) (tiny : 16*e ≤ b)
    {ω : Config} {x y : Site} (near : ℓ x ≤ h) (far : b ≤ ℓ y)
    (bright : Walk (openSites ω ∩ V) x y)
    (miss : ∀ a ∈ B, ¬ Walk ((openSites ω ∩ V) ∩ {z | ℓ z ≤ b}) x a) :
    let A := arm V ℓ r (b/8)
    ω ∈ Shore.rimSignedSpare A A := by
  let R := min r (b/8)
  have low : h ≤ R := by linarith only [ep,show h+3*e ≤ R from spare]
  have high : R ≤ b/8 := min_le_right ..
  have rank : R ≤ r := min_le_left ..
  let ν : Config := fun i => if ℓ i ≤ b then ω i else false
  have cut : openSites ν ∩ V = (openSites ω ∩ V) ∩ {z | ℓ z ≤ b} := by
    ext z
    by_cases hz : ℓ z ≤ b <;> simp [openSites,ν,hz]
  have fail : ∀ a ∈ B, ¬ Walk (openSites ν ∩ V) x a := by rw [cut]; exact miss
  rcases bright.stay_or_first_exit (D:={z | ℓ z ≤ b/2})
      (show ℓ x ≤ b/2 by linarith only [near,low,high,bp]) with stay | ⟨t,z,w,edge,zcol,zoff⟩
  · have upper : ℓ y ≤ b/2 := (Walk.target_mem stay).2
    linarith only [far,upper,bp]
  have reached : b/2 < ℓ z := lt_of_not_ge zoff
  have pay := (abs_le.mp (G.step t (Walk.target_mem w).1.2 z zcol.2 edge)).2
  have stop : ℓ t ≤ b/2 := (Walk.target_mem w).2
  have path : Walk (openSites ν ∩ V) x z := by
    rw [cut]
    refine (w.mono (show (openSites ω ∩ V) ∩ {i | ℓ i ≤ b/2} ⊆
      (openSites ω ∩ V) ∩ {i | ℓ i ≤ b} from ?_)).tail edge
      ⟨zcol,show ℓ z ≤ b by linarith only [pay,stop,tiny,bp]⟩
    rintro i ⟨yes,hi⟩
    exact ⟨yes,(show ℓ i ≤ b/2 from hi).trans (half_le_self bp.le)⟩
  obtain ⟨U,W,i,j,a,d,dis,uc,wc,ni,nj,fa,fd,pi,pj⟩ :=
    short_arms_of_linear_miss dom G ep
      (show h+3*e ≤ b/4 by linarith only [spare.trans high,bp])
      (by linarith only [tiny,bp]) near reached path fail
  have dark {S : Set Site} (sub : S ⊆ {z | ν z = false} ∩ V) {p q : Site}
      (start : ℓ p ≤ h+3*e) (finish : b/4-2*e ≤ ℓ q) (walk : Walk S p q) :
      ColorForces S (flipColors ω) (arm V ℓ r (b/8)) := by
    have charge := dark_arm_inside_buffer (ω:=ω) G.step
      (by linarith only [tiny,bp] : 2*e ≤ b/2) (show R ≤ b by linarith only [high,bp]) bp
      (sub.trans inter_subset_right) (by
        intro z hz close
        simpa only [ν,ite_eq_left close] using (show ν z = false from (sub hz).1))
      (start.trans spare) (by linarith only [finish,tiny] : b/8 ≤ ℓ q) walk
    intro η same
    obtain ⟨u,v,hu,hv,track⟩ := charge same
    exact ⟨u,v,hu.trans rank,hv,track⟩
  have full : ω ∈ arm V ℓ r (b/8) :=
    ⟨x,y,near.trans (low.trans rank),by linarith only [bp,far],bright⟩
  exact Or.inr (Or.inl ⟨⟨U,W,dis,dark uc ni fa pi,dark wc nj fd pj⟩,
    by change flipColors (flipColors ω) ∈ arm V ℓ r (b/8); rw [Shore.rim_flip_involutive ω]; exact full⟩)

#print axioms local_miss_forces_triple
end KiwiLean.R398.Arm.Transform.Stop.Peel
