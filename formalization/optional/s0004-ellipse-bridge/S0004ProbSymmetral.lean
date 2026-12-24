import S0004ProbChordProfiles

/-! Centering actual vertical chords, extending the induced reflection across
possibly flat end faces, and detecting nonaffine interior midpoint graphs. -/
namespace KiwiLean.S0004.Chords
open Set Filter MeasureTheory
open scoped Topology
open KiwiLean.S0004.IID
noncomputable section

abbrev Cart := ℝ×ℝ
private def deck (K : CartBody) : Set (Cart×Cart) :=
  ((K:Set Cart) ×ˢ (K:Set Cart)) ∩ {z | z.1.1=z.2.1}
private def flatten (z : Cart×Cart) : Cart := (z.1.1,(z.1.2-z.2.2)/2)

/-- The symmetral is a linear image of a *compact* convex set of pairs that
have the same x coordinate. Thus no endpoint-continuity of the width
function is required to prove closedness. -/
def centered (K : CartBody) : CartBody where
  carrier:=flatten '' deck K
  convex' := by
    rintro p ⟨⟨a,b⟩,hp,rfl⟩ q ⟨⟨c,d⟩,hq,rfl⟩ u v hu hv hs
    refine ⟨(u • a+v • c,u • b+v • d),⟨⟨K.convex hp.1.1 hq.1.1 hu hv hs,K.convex hp.1.2 hq.1.2 hu hv hs⟩,?_⟩,?_⟩
    · change u*a.1+v*c.1=u*b.1+v*d.1; rw [show a.1=b.1 from hp.2,show c.1=d.1 from hq.2]
    · apply Prod.ext
      · rfl
      · change (u*a.2+v*c.2-(u*b.2+v*d.2))/2=u*((a.2-b.2)/2)+v*((c.2-d.2)/2); ring
  isCompact' := ((K.isCompact.prod K.isCompact).inter_right (isClosed_eq (by fun_prop) (by fun_prop))).image (by unfold flatten; fun_prop)
  nonempty' := by obtain ⟨a,ha⟩:=K.nonempty; exact ⟨_,⟨(a,a),⟨⟨ha,ha⟩,rfl⟩,rfl⟩⟩

lemma centered_mem (K : CartBody) (x v : ℝ) :
    (x,v)∈centered K ↔ x∈domain K ∧ -halfWidth (upper K) (negLower K) x≤v ∧ v≤halfWidth (upper K) (negLower K) x := by
  constructor
  · rintro ⟨⟨⟨u,a⟩,⟨w,b⟩⟩,⟨⟨ha,hb⟩,he⟩,hq⟩
    change u=w at he; subst w
    have ex:=show u=x from congrArg Prod.fst hq
    have ey:=show (a-b)/2=v from congrArg Prod.snd hq
    subst x; subst v
    refine ⟨⟨(u,a),ha,rfl⟩,?_⟩; unfold halfWidth
    constructor <;> linarith [le_upper ha,lower_le ha,le_upper hb,lower_le hb]
  · rintro ⟨hx,hL,hU⟩
    dsimp [halfWidth] at hL hU
    let lo:= -negLower K x
    have h0:(x,lo)∈K:=lower_mem hx
    by_cases h:0≤v
    · have h1:(x,lo+2*v)∈K := (mem_between K _ _).mpr ⟨hx,by dsimp [lo]; linarith,by dsimp [lo]; linarith⟩
      exact ⟨((x,lo+2*v),(x,lo)),⟨⟨h1,h0⟩,rfl⟩,Prod.ext rfl (by dsimp [flatten];ring)⟩
    · have h1:(x,lo-2*v)∈K := (mem_between K _ _).mpr ⟨hx,by dsimp [lo]; linarith,by dsimp [lo]; linarith⟩
      exact ⟨((x,lo),(x,lo-2*v)),⟨⟨h0,h1⟩,rfl⟩,Prod.ext rfl (by dsimp [flatten];ring)⟩

lemma centered_eq_slab (K : CartBody) : (centered K : Set Cart)=slab (domain K) (upper K) (negLower K) 0 := by
  ext ⟨x,y⟩
  change (x,y)∈centered K ↔ _
  rw [centered_mem]; simp [slab]

lemma area_centered (K : CartBody) : volume (centered K : Set Cart)=volume (K:Set Cart) := by
  rw [centered_eq_slab,←slab_original K]
  exact (slab_area_eq _ (domain_compact K).measurableSet _ _ (upper_measurable K) (negLower_measurable K) 1).symm

def cartDisk (R : ℝ) : Set Cart := {p | p.1^2+p.2^2≤R^2}

lemma centered_subset_disk {K : CartBody} {R : ℝ} (hK : (K:Set Cart)⊆cartDisk R) : (centered K : Set Cart)⊆cartDisk R := by
  rintro p ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,⟨⟨ha,hb⟩,he⟩,rfl⟩
  change x=y at he; subst y
  change x^2+((a-b)/2)^2≤R^2
  nlinarith [show x^2+a^2≤R^2 from hK ha,show x^2+b^2≤R^2 from hK hb,sq_nonneg (a+b)]

/-- If every proper ordered triple is on its interpolated chord, one common
affine function covers the entire open interval (no unproved Jensen step). -/
lemma affine_of_no_bend {A B:ℝ} (hc:A<B) (f:ℝ→ℝ)
    (h : ∀a∈Ioo A B,∀ s∈Ioo A B,∀ b∈Ioo A B,a<s→s<b→f s=chordLine a b (f a) (f b) s) :
    ∃ k l:ℝ,∀x∈Ioo A B,f x=k*x+l := by
  let u:=(2*A+B)/3; let v:=(A+2*B)/3
  have hu:u∈Ioo A B:=by dsimp [u]; constructor <;> linarith
  have hv:v∈Ioo A B:=by dsimp [v]; constructor <;> linarith
  have huv:u<v:=by dsimp [u,v]; linarith
  let k:=(f v-f u)/(v-u); let l:=f u-k*u
  have eu:f u=k*u+l:=by dsimp [l];ring
  have ev:f v=k*v+l:= by dsimp [l,k];field_simp [huv.ne'];ring
  have cross {a s b : ℝ} (ha:a∈Ioo A B) (hs:s∈Ioo A B) (hb:b∈Ioo A B) (has:a<s) (hsb:s<b) :
      (b-a)*f s=(b-s)*f a+(s-a)*f b := by
    have e:=h a ha s hs b hb has hsb
    exact (mul_comm _ _).trans ((eq_div_iff (sub_ne_zero.mpr (has.trans hsb).ne')).mp e)
  refine ⟨k,l,fun x hx=>?_⟩
  rcases lt_trichotomy x u with hxu|rfl|hux
  · have H:=cross hx hu hv hxu huv
    rw [eu,ev] at H
    apply (mul_left_injective₀ (sub_ne_zero.mpr huv.ne'))
    nlinarith only [H]
  · exact eu
  · rcases lt_trichotomy x v with hxv|rfl|hvx
    · have H:=cross hu hx hv hux hxv; rw [eu,ev] at H
      apply (mul_left_injective₀ (sub_ne_zero.mpr huv.ne')); nlinarith only [H]
    · exact ev
    · have H:=cross hu hv hx huv hvx; rw [eu,ev] at H
      apply (mul_left_injective₀ (sub_ne_zero.mpr huv.ne')); nlinarith only [H]

def oblique (k l : ℝ) (p:Cart) : Cart := (p.1,2*(k*p.1+l)-p.2)

lemma oblique_invol (k l : ℝ) (p:Cart) : oblique k l (oblique k l p)=p := by ext <;> simp [oblique]

lemma interior_fst {K : CartBody} {p:Cart} (hp:p∈interior (K:Set Cart)) : p.1∈Ioo (leftEnd K) (rightEnd K) := by
  have hi : p.1∈interior (domain K):=mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset ((isOpenMap_fst _ isOpen_interior).mem_nhds ⟨p,hp,rfl⟩) (Set.image_mono interior_subset)
  simpa [domain_eq,interior_Icc] using hi

/-- Affineness is required only on the *open* projection. A flat vertical end
face is recovered by the closedness of the entire reflected body. -/
theorem oblique_preserves (K : CartBody) (hI:(interior (K:Set Cart)).Nonempty)
    (k l:ℝ) (hc:∀x∈Ioo (leftEnd K) (rightEnd K),midChord (upper K) (negLower K) x=k*x+l) :
    oblique k l '' (K:Set Cart)=(K:Set Cart) := by
  have in0 : interior (K:Set Cart)⊆(oblique k l) ⁻¹' (K:Set Cart) := by
    rintro ⟨x,y⟩ hp
    have H:=hc x (interior_fst hp)
    have hb:=(mem_between K x y).mp (interior_subset hp)
    apply (mem_between K x _).mpr
    unfold midChord at H
    exact ⟨hb.1,by linarith [hb.2.2],by linarith [hb.2.1]⟩
  have e:=K.convex.closure_interior_eq_closure_of_nonempty_interior hI
  have hfull:(K:Set Cart)⊆oblique k l ⁻¹' (K:Set Cart) := by
    have hc : Continuous (oblique k l) := by unfold oblique; fun_prop
    calc
      (K:Set Cart) = closure (interior (K:Set Cart)) := (e.trans K.isClosed.closure_eq).symm
      _ ⊆ _ := closure_minimal in0 (K.isClosed.preimage hc)
  refine subset_antisymm (Set.image_subset_iff.mpr hfull) (fun p hp=>?_)
  exact ⟨oblique k l p,hfull hp,oblique_invol k l p⟩

#print axioms area_centered
#print axioms centered_subset_disk
#print axioms oblique_preserves
end
end KiwiLean.S0004.Chords
