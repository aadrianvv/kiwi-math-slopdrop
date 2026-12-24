import ConditionalMass
import Mathlib.MeasureTheory.Group.Prod

/-! Independent of AF, cluster limits and order-type continuity. After
conditioning on the true extreme abscissae, use their *sampled* heights as
parameters. Ordinary Lebesgue measure is preserved by adding their affine
joining line to every interior ordinate. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function
open scoped ENNReal BigOperators
noncomputable section
variable {m : ℕ}

private def addr (m : ℕ) : Fin 2⊕Fin m → Fin (m+2)
  | .inl i => if i=0 then 0 else Fin.last (m+1)
  | .inr i => midSite i

private def address (m : ℕ) : (Fin 2⊕Fin m)≃Fin (m+2) :=
  Equiv.ofBijective (addr m) (by
    constructor
    · rintro (e|i) (d|j)
      · fin_cases e <;> fin_cases d <;> simp [addr]
      · intro he
        have H := congrArg Fin.val he
        change (if e=0 then (0 : Fin (m+2)) else Fin.last (m+1)).val=j.val+1 at H
        have hj := j.isLt
        split at H
        · change (0:ℕ)=j.val+1 at H; omega
        · change m+1=j.val+1 at H; omega
      · intro he
        have H := congrArg Fin.val he
        change i.val+1=(if d=0 then (0 : Fin (m+2)) else Fin.last (m+1)).val at H
        have hi := i.isLt
        split at H
        · change i.val+1=(0:ℕ) at H; omega
        · change i.val+1=m+1 at H; omega
      · intro he; congr 1; apply Fin.ext; have H:=congrArg Fin.val he
        simpa [addr,midSite] using H
    · intro r; rcases site_cases r with rfl | rfl | ⟨i,rfl⟩
      · exact ⟨.inl 0,rfl⟩
      · exact ⟨.inl 1,by simp [addr]⟩
      · exact ⟨.inr i,rfl⟩)

private def joinEnds (m : ℕ) (p : (Fin 2→ℝ)×(Fin m→ℝ)) : Fin (m+2)→ℝ :=
  fun i=>Sum.elim p.1 p.2 ((address m).symm i)

private lemma join_preserving (m : ℕ) : MeasurePreserving (joinEnds m) volume volume :=
by
  have p := reindex_preserving (address m).symm
  exact p.comp (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2⊕Fin m=>ℝ))

private lemma join_at (p : (Fin 2→ℝ)×(Fin m→ℝ)) (z : Fin 2⊕Fin m) :
    joinEnds m p (addr m z)=Sum.elim p.1 p.2 z := by
  change Sum.elim p.1 p.2 ((address m).symm ((address m) z))=_
  rw [Equiv.symm_apply_apply]

/-- The actual line through the two sampled extreme heights. -/
def movingLine (x : ℕ→ℝ) (p : Fin 2→ℝ) (q : ℝ) : ℝ :=
  ((x (m+1)-q)*p 0+(q-x 0)*p 1)/(x (m+1)-x 0)

lemma moving_ends (x : ℕ→ℝ) (hx : StrictMono x) (p : Fin 2→ℝ) :
    movingLine (m:=m) x p (x 0)=p 0 ∧ movingLine (m:=m) x p (x (m+1))=p 1 := by
  have hn := sub_ne_zero.mpr (hx (show 0 < m+1 by omega)).ne'
  simp [movingLine,hn]

/-- Put the actual two heights at the ends and unflatten the m middle heights. -/
def sampleHeights (x : ℕ→ℝ) (w : (Fin 2→ℝ)×(Fin m→ℝ)) (i : Fin (m+2)) : ℝ :=
  pad w.2 i+movingLine (m:=m) x w.1 (absc m x i)

/-- The moving (sampled-endpoint dependent) baseline is genuinely jointly
measure preserving on Lebesgue product, rather than a fixed-line substitution. -/
theorem sampleHeights_preserving (x : ℕ→ℝ) (hx : StrictMono x) :
    MeasurePreserving (sampleHeights (m:=m) x) volume volume := by
  let B (p : Fin 2→ℝ) (i : Fin m) := movingLine (m:=m) x p (x (i.val+1))
  have M : Measurable (uncurry (fun p z => z+B p)) := by
    apply Measurable.of_eval; intro i
    change Measurable (fun z : (Fin 2→ℝ)×(Fin m→ℝ) => z.2 i+movingLine (m:=m) x z.1 (x (i.val+1)))
    unfold movingLine; fun_prop
  have S := (MeasurePreserving.id (volume : Measure (Fin 2→ℝ))).skew_product M
    (ae_of_all _ fun p => (measurePreserving_add_right (volume : Measure (Fin m→ℝ)) (B p)).map_eq)
  have E : sampleHeights (m:=m) x = joinEnds m ∘ (fun p : (Fin 2→ℝ)×(Fin m→ℝ) => (p.1,p.2+B p.1)) := by
    funext w i
    rcases site_cases i with rfl | rfl | ⟨u,rfl⟩
    · change _=joinEnds m _ (addr m (.inl 0)); rw [join_at]
      simp [sampleHeights,absc,(moving_ends (m:=m) x hx w.1).1]
    · change _=joinEnds m _ (addr m (.inl 1)); rw [join_at]
      simp [sampleHeights,absc,(moving_ends (m:=m) x hx w.1).2]
    · change _=joinEnds m _ (addr m (.inr u)); rw [join_at]
      change pad w.2 (midSite u) + movingLine (m:=m) x w.1 (x (u.val+1)) =
        w.2 u + movingLine (m:=m) x w.1 (x (u.val+1))
      rw [pad_mid]
  rw [E]; exact (join_preserving m).comp S

theorem sampleHeights_turn (x : ℕ→ℝ) (p : Fin 2→ℝ) (z : Fin m→ℝ) (i j k : Fin (m+2)) :
    turn (absc m x) (sampleHeights x (p,z)) i j k = turn (absc m x) (pad z) i j k := by
  unfold turn sampleHeights movingLine absc; ring

lemma sampleHeights_hull (x : ℕ→ℝ) (hx : StrictMono x) (p : Fin 2→ℝ) (z : Fin m→ℝ)
    (hg : NoThree (absc m x) (pad z)) :
    ConvexIndependent ℝ (fun i=>(absc m x i,sampleHeights x (p,z) i)) ↔
    ConvexIndependent ℝ (fun i=>(absc m x i,pad z i)) := by
  have hr : NoThree (absc m x) (sampleHeights x (p,z)) := by
    intro i j k hi hk; rw [sampleHeights_turn]; exact hg i j k hi hk
  rw [convexIndependent_iff_sides _ _ (absc_strict hx) hr,convexIndependent_iff_sides _ _ (absc_strict hx) hg]
  simp only [UpperAt,turn_neg,sampleHeights_turn]

private lemma axis_site_mem {K : Set Plane} (hc : Convex ℝ K) (x : ℕ→ℝ) (hx : StrictMono x)
    (p : Fin 2→ℝ) (h0 : (x 0,p 0)∈K) (h1 : (x (m+1),p 1)∈K) (u : Fin m) :
    (x (u.val+1),movingLine (m:=m) x p (x (u.val+1)))∈K := by
  let a:=x 0; let b:=x (m+1); let q:=x (u.val+1)
  have ab : a < b := hx (by omega)
  have aq : a < q := hx (by omega)
  have qb : q < b := hx (by have hu:=u.isLt; omega)
  have D := sub_pos.mpr ab
  let c:=(b-q)/(b-a); let d:=(q-a)/(b-a)
  have H := hc h0 h1 (show 0≤c from div_nonneg (sub_nonneg.mpr qb.le) D.le)
    (show 0≤d from div_nonneg (sub_nonneg.mpr aq.le) D.le)
    (show c+d=1 by dsimp [c,d]; field_simp [D.ne']; ring)
  have E : c • (x 0,p 0)+d • (x (m+1),p 1) = (q,movingLine (m:=m) x p q) := by
    apply Prod.ext
    · change c*a+d*b=q; dsimp [c,d]; field_simp [D.ne']; ring
    · change c*p 0+d*p 1=((b-q)*p 0+(q-a)*p 1)/(b-a); dsimp [c,d]; ring
  rwa [E] at H

/-- For *any actual convex planar body* (whose sampled vertical chords are
[lo,up]), the true ordinate-fibre mass equals the endpoint integral of the
sum of products of complementary chain volumes. There is no AF, no
independence claim for the two extrema, and no global smoothness hypothesis. -/
theorem labelledFibre_endpoint_chain_mass {K : Set Plane} (hK : MeasurableSet K) (hc : Convex ℝ K)
    (x : ℕ→ℝ) (hx : StrictMono x) (lo up : Fin (m+2)→ℝ)
    (hgraph : ∀ i w,(absc m x i,w)∈K ↔ w∈Icc (lo i) (up i)) :
    volume (labelledFibre K (absc m x)) =
      ∫⁻ p : Fin 2→ℝ, {p' : Fin 2→ℝ | (x 0,p' 0)∈K ∧ (x (m+1),p' 1)∈K}.indicator
        (fun p' => ∑ s : Finset (Fin m),
          volume (selectedChain x (fun i=>up (midSite i)-movingLine (m:=m) x p' (x (i.val+1))) s)*
          volume (selectedChain x (fun i=>movingLine (m:=m) x p' (x (i.val+1))-lo (midSite i)) sᶜ)) p := by
  classical
  let E := labelledFibre K (absc m x)
  let T := sampleHeights (m:=m) x
  let R : Set (Fin 2→ℝ) := {p | (x 0,p 0)∈K ∧ (x (m+1),p 1)∈K}
  have hm : MeasurableSet E := measurable_prodMk_left (x:=absc m x) (measurable_fibre_pair hK)
  have mp : MeasurePreserving T volume volume := sampleHeights_preserving x hx
  change volume E=∫⁻ p, R.indicator _ p
  rw [←mp.measure_preimage hm.nullMeasurableSet]
  change (volume.prod volume) (T ⁻¹' E)=_
  rw [Measure.prod_apply (mp.measurable hm)]
  apply lintegral_congr; intro p
  let q (i : Fin m) := x (i.val+1)
  let U (i : Fin m) := up (midSite i)-movingLine (m:=m) x p (q i)
  let V (i : Fin m) := movingLine (m:=m) x p (q i)-lo (midSite i)
  have endpoint (z : Fin m→ℝ) : T (p,z) 0=p 0 ∧ T (p,z) (Fin.last (m+1))=p 1 := by
    simp [T,sampleHeights,absc,(moving_ends (m:=m) x hx p).1,(moving_ends (m:=m) x hx p).2]
  have band (z : Fin m→ℝ) (i : Fin m) : (absc m x (midSite i),T (p,z) (midSite i))∈K ↔
      -V i≤z i ∧ z i≤U i := by
    rw [hgraph]; change lo (midSite i) ≤ pad z (midSite i)+movingLine (m:=m) x p (q i) ∧
      pad z (midSite i)+movingLine (m:=m) x p (q i)≤up (midSite i) ↔ _
    rw [pad_mid]; dsimp [U,V]; constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith
  by_cases hp : p∈R
  · have hU (i) : 0≤U i := sub_nonneg.mpr ((hgraph (midSite i) _).mp (axis_site_mem hc x hx p hp.1 hp.2 i)).2
    have hV (i) : 0≤V i := sub_nonneg.mpr ((hgraph (midSite i) _).mp (axis_site_mem hc x hx p hp.1 hp.2 i)).1
    have eq : Prod.mk p ⁻¹' T ⁻¹' E =ᵐ[volume] flattenedEvent x U V := by
      filter_upwards [ae_noThree_fixed_ends (absc m x) (absc_strict hx)] with z hz
      apply propext
      change ((∀i, (absc m x i,T (p,z) i)∈K) ∧ _) ↔ _
      rw [sampleHeights_hull x hx p z hz]
      apply and_congr_left; intro _
      constructor
      · intro h i; exact (band z i).mp (h _)
      · intro h i
        rcases site_cases i with rfl | rfl | ⟨u,rfl⟩
        · rw [(endpoint z).1]; exact hp.1
        · rw [(endpoint z).2]; exact hp.2
        · exact (band z u).mpr (h u)
    rw [measure_congr eq,flattened_volume x hx U V hU hV,indicator_of_mem hp]
  · have empty : Prod.mk p ⁻¹' T ⁻¹' E=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro z hz
      apply hp
      exact ⟨by simpa only [(endpoint z).1,absc,Fin.val_zero] using hz.1 0,
        by simpa only [(endpoint z).2,absc,Fin.val_last] using hz.1 (Fin.last (m+1))⟩
    rw [empty,measure_empty,indicator_of_notMem hp]

def completedKnots (x : Fin (m+2)→ℝ) (i : ℕ) : ℝ :=
  if h:i<m+2 then x ⟨i,h⟩ else x (Fin.last (m+1))+((i-(m+1):ℕ):ℝ)

private lemma completedKnots_strict (x : Fin (m+2)→ℝ) (hx : StrictMono x) : StrictMono (completedKnots x) := by
  apply strictMono_nat_of_lt_succ; intro i
  by_cases hk : i+1<m+2
  · have hi : i<m+2 := by omega
    rw [completedKnots,completedKnots,dite_eq_left hi,dite_eq_left hk]
    exact hx (show (⟨i,hi⟩ : Fin (m+2))<⟨i+1,hk⟩ by exact Nat.lt_succ_self _)
  · by_cases hi : i<m+2
    · have h : i=m+1 := by omega
      subst i
      simp only [completedKnots,dite_eq_left hi,dite_eq_right hk]
      change x (Fin.last (m+1))<x (Fin.last (m+1))+(((m+1+1)-(m+1):ℕ):ℝ)
      simp
    · simp only [completedKnots,dite_eq_right hi,dite_eq_right hk,add_lt_add_iff_left]
      exact_mod_cast (show i-(m+1) < i+1-(m+1) by omega)

@[simp] private lemma completedKnots_absc (x : Fin (m+2)→ℝ) : absc m (completedKnots x)=x := by
  funext i; simp [absc,completedKnots,i.isLt]

/-- The combined ordered-abscissa/endpoint/chain formula for the original
normalized iid planar law. A profile may encode an empty vertical section
outside its projection by choosing lo(q)>up(q). -/
theorem polygonProb_endpoint_chain_law {K : Set Plane} (hK : MeasurableSet K) (hc : Convex ℝ K)
    (hp : volume K≠0) (hf : volume K≠⊤) (lo up : ℝ→ℝ)
    (hgraph : ∀q w,(q,w)∈K ↔ w∈Icc (lo q) (up q)) :
    polygonProb (m+2) K = (volume K)⁻¹^(m+2)*((m+2).factorial:ℝ≥0∞)*
      ∫⁻ u in ordered (m+2), ∫⁻ p : Fin 2→ℝ,
        {p' : Fin 2→ℝ | (u 0,p' 0)∈K ∧ (u (Fin.last (m+1)),p' 1)∈K}.indicator
          (fun p' => ∑ s : Finset (Fin m),
            volume (selectedChain (completedKnots u) (fun i=>up (u (midSite i))-
              movingLine (m:=m) (completedKnots u) p' (u (midSite i))) s)*
            volume (selectedChain (completedKnots u) (fun i=>movingLine (m:=m) (completedKnots u) p'
              (u (midSite i))-lo (u (midSite i))) sᶜ)) p := by
  rw [polygonProb_ordered _ hK hp hf]; congr 1
  apply setLIntegral_congr_fun (measurable_ordered _); intro u hu
  let X:=completedKnots u
  have hX : StrictMono X := completedKnots_strict u hu
  have e : absc m X=u := completedKnots_absc u
  have g : ∀i w,(absc m X i,w)∈K ↔ w∈Icc (lo (u i)) (up (u i)) := by
    rw [e]; intro i; exact hgraph (u i)
  have he := labelledFibre_endpoint_chain_mass hK hc X hX (lo ∘ u) (up ∘ u) g
  rw [e] at he
  have h0 : X 0 = u 0 := congrFun e 0
  have h1 : X (m+1)=u (Fin.last (m+1)) := congrFun e (Fin.last (m+1))
  have hm (i:Fin m) : X (i.val+1)=u (midSite i) := congrFun e (midSite i)
  simpa only [X,Function.comp_apply,h0,h1,hm] using he

#print axioms polygonProb_endpoint_chain_law
#print axioms sampleHeights_preserving
#print axioms labelledFibre_endpoint_chain_mass
end
end KiwiLean.S0004.IID
