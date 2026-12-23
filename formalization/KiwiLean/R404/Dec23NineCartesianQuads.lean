import KiwiLean.R404.Dec23GPSLocalTileFacts
import KiwiLean.R404.Dec23GPSQuadComparison
/-! Genuine ordinary rectangular test quads. A compact connected
crossing of the 6-by-1 Cartesian strip entails one of nine fixed
aspect-two tests. This is a continuum argument: no assumption that
the connected witness is arcwise connected. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Real Set GPSQuad MeasureTheory TopologicalSpace
open scoped ENNReal Classical Topology

def coordinatePair : Plane ≃ₗ[ℝ] ℝ×ℝ where
  toFun z := (z 0,z 1)
  invFun v := WithLp.toLp 2 ![v.1,v.2]
  left_inv z := by ext i;fin_cases i <;> rfl
  right_inv v := by rcases v with ⟨x,y⟩;rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lowerOffset (d:ℝ):(ℝ×ℝ)≃ₜℝ×ℝ where
  toFun z:=(z.1,z.2-d)
  invFun z:=(z.1,z.2+d)
  left_inv z:=by ext <;> simp
  right_inv z:=by ext <;> simp
  continuous_toFun:=continuous_fst.prodMk (continuous_snd.sub continuous_const)
  continuous_invFun:=continuous_fst.prodMk (continuous_snd.add continuous_const)

def cartLong (vert:Bool)(z:Plane):ℝ:=if vert then z 1 else z 0
def cartWidth (vert:Bool)(z:Plane):ℝ:=if vert then z 0 else z 1
def cartesianBox (vert:Bool) (a b h:ℝ) (hp:0<h):Quad Plane :=
  let base:=coordinatePair.toContinuousLinearEquiv.toHomeomorph
  let chart:=if vert then base.trans (Homeomorph.prodComm ℝ ℝ) else base
  ⟨chart.trans (lowerOffset (b+h)),a,a+h,h,by linarith,hp⟩

private theorem cartesian_pair (v:Bool)(a b h:ℝ)(hp:0<h)(z:Plane):
    (cartesianBox v a b h hp).chart z=(cartLong v z,cartWidth v z-(b+h)):=by
  cases v <;> rfl
private theorem cartLong_cont (v:Bool):Continuous (cartLong v):=by
  cases v
  · exact coordinatePair.toContinuousLinearEquiv.continuous.fst
  · exact coordinatePair.toContinuousLinearEquiv.continuous.snd

/-- Clip at two exact heights, preserving a true compact connected
witness on the original plane. -/
theorem crop_cartesian {K:Set Plane} (hk:IsCompact K)(hc:IsPreconnected K)(v:Bool)
    {a b:ℝ}(ab:a<b)(low:∃x∈K,cartLong v x≤a)(high:∃x∈K,b≤cartLong v x):
    ∃ S:Set Plane, IsCompact S ∧ IsPreconnected S ∧ S⊆K ∧
      (∀x∈S, a≤cartLong v x ∧ cartLong v x≤b) ∧
      (∃x∈S,cartLong v x=a) ∧ ∃x∈S,cartLong v x=b:=by
  let :CompactSpace K:=isCompact_iff_compactSpace.mp hk
  let :PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp hc
  obtain ⟨l,hl,lft⟩:=low
  obtain ⟨r,hr,rgt⟩:=high
  obtain ⟨H,kh,ch,band,⟨c,cin,ce⟩,d,din,de⟩:=GPSContinuum.strip_component
    ((cartLong_cont v).comp (continuous_subtype_val (p:=(·∈K)))) ab ⟨⟨l,hl⟩,lft⟩ ⟨⟨r,hr⟩,rgt⟩
  refine ⟨Subtype.val '' H,kh.image continuous_subtype_val,ch.isPreconnected.image _ continuous_subtype_val.continuousOn,
    fun _ ⟨x,_,e⟩=>e ▸ x.prop,?_,⟨c,mem_image_of_mem _ cin,ce⟩,d,mem_image_of_mem _ din,de⟩
  rintro _ ⟨x,xin,rfl⟩
  exact band xin

private theorem planar_cartesian_crossed {K V:Set Plane}(hk:IsCompact K)(hc:IsPreconnected K)
    (sub:K⊆V)(v:Bool)(a b h:ℝ)(hp:0<h)(low:∃x∈K,cartLong v x≤a)
    (high:∃x∈K,a+h≤cartLong v x)(wide:∀x∈K,b≤cartWidth v x ∧ cartWidth v x≤b+2*h):
    crossed V (cartesianBox v a b h hp):=by
  obtain ⟨S,sk,sc,ss,band,⟨l,il,el⟩,r,ir,er⟩:=crop_cartesian hk hc v (by linarith : a<a+h) low high
  have tight (z:Plane)(zS:z∈S):|cartWidth v z-(b+h)|≤h:= by
    obtain ⟨lo,hi⟩:=wide z (ss zS)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨S,sk,sc,?_,⟨l,il,?_⟩,r,ir,?_⟩
  · intro x hx
    refine ⟨?_,sub (ss hx)⟩
    change a≤((cartesianBox v a b h hp).chart x).1 ∧ _ ≤ a+h ∧ |((cartesianBox v a b h hp).chart x).2|≤h
    rw [cartesian_pair]
    exact ⟨(band x hx).1,(band x hx).2,tight x hx⟩
  · change ((cartesianBox v a b h hp).chart l).1=a ∧ |((cartesianBox v a b h hp).chart l).2|≤h
    rw [cartesian_pair];exact ⟨el,tight l il⟩
  · change ((cartesianBox v a b h hp).chart r).1=a+h ∧ |((cartesianBox v a b h hp).chart r).2|≤h
    rw [cartesian_pair];exact ⟨er,tight r ir⟩

def nineQuads (h:ℝ)(hp:0<h): Fin 5 ⊕ Fin 4 → Quad Plane :=
  Sum.elim (fun i=>cartesianBox true 0 ((i.val:ℝ)*h) h hp)
    (fun j=>cartesianBox false (((j.val:ℝ)+1)*h) 0 h hp)

theorem nine_cartesian_tests {V K:Set Plane} (hk:IsCompact K)(hc:IsPreconnected K)
    (sub:K⊆V){h:ℝ}(hp:0<h)(low:∃x∈K,x 1≤0)(high:∃x∈K,h≤x 1)
    (wide:∀x∈K,0≤x 0∧x 0≤6*h):
    ∃i:Fin 5 ⊕ Fin 4, crossed V (nineQuads h hp i):=by
  obtain ⟨S,sk,sc,ss,yband,⟨l,il,el⟩,r,ir,er⟩:=crop_cartesian hk hc true hp low high
  obtain ⟨m,im,least⟩:=sk.exists_isMinOn ⟨l,il⟩ (cartLong_cont false).continuousOn
  have mx:0≤m 0:=(wide m (ss im)).1
  let j:ℕ:=min ⌊m 0/h⌋₊ 4
  have j4:j≤4:=min_le_right _ _
  have jx:(j:ℝ)*h≤m 0:=by
    apply (le_div_iff₀ hp).mp
    exact (by exact_mod_cast min_le_left ⌊m 0/h⌋₊ 4 : (j:ℝ)≤(⌊m 0/h⌋₊:ℕ)).trans
      (Nat.floor_le (div_nonneg mx hp.le))
  by_cases fits:∀z∈S,z 0≤((j:ℝ)+2)*h
  · refine ⟨Sum.inl ⟨j,by omega⟩,planar_cartesian_crossed sk sc (ss.trans sub) true _ _ _ hp
       ⟨l,il,el.le⟩ ⟨r,ir,by simpa only [zero_add] using er.ge⟩ ?_⟩
    intro z hz
    change (j:ℝ)*h≤z 0 ∧ z 0≤(j:ℝ)*h+2*h
    have least':m 0≤z 0:=least hz
    exact ⟨jx.trans least',by linarith only [fits z hz]⟩
  · push Not at fits
    obtain ⟨z,hz,far⟩:=fits
    have jlt:j<4:=by
      by_contra! no
      have eq:j=4:=by omega
      rw [eq] at far
      norm_num only [Nat.cast_ofNat] at far
      linarith only [far,(wide z (ss hz)).2]
    have eq:j=⌊m 0/h⌋₊:=by unfold j at *;omega
    have narrow:m 0≤((j:ℝ)+1)*h:=by
      apply (div_le_iff₀ hp).mp
      rw [eq];exact (Nat.lt_floor_add_one _).le
    refine ⟨Sum.inr ⟨j,jlt⟩,planar_cartesian_crossed sk sc (ss.trans sub) false _ _ _ hp
      ⟨m,im,narrow⟩ ⟨z,hz,?_⟩ ?_⟩
    · change ((j:ℝ)+1)*h+h≤z 0
      linarith only [far]
    · intro x hx
      have b:=yband x hx
      change 0≤x 1 ∧ x 1≤h at b
      exact ⟨b.1,by change x 1≤0+2*h;linarith only [b.2,hp]⟩

#print axioms crop_cartesian
#print axioms nine_cartesian_tests
end KiwiLean.R404.Triangular.GPSPlane