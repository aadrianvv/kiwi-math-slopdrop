import KiwiLean.R404.Dec25CorridorLiteralSideStrip
import KiwiLean.R404.Dec25CorridorPolygonPrice

/-! A true straight segment in the unpainted board can be tested by
a positively thick rectangular port, at a cost that vanishes in the
ordered physical resolution limits. The price is uniform in the
other bank and all geometry away from a single one-sided neighborhood.
No monotone assumption on other observables of the sample is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory
open KiwiLean.R398.Arm (critical)
open scoped Classical

theorem literal_side_price {ε:ℝ}(ep:0<ε):
    ∃ K n M:ℕ,1≤K ∧ 1≤n ∧ 1≤M ∧
    ∀ {l h k:ℤ}{r t H N:ℕ}(D P:Set Site), h<l+((N*r:ℕ):ℤ) →
      n≤r → K*(r+1)<t → 20≤t+2+r → M*(t+2+r)≤H →
      (∀z:Site,l≤z.1→z.1≤h→k≤z.2→z.2≤k+((t:ℤ)+2)→z∈D) →
      (∀a∈P,∀x:ℤ,l≤x→x≤h→a∉boxAround (x,k) (t+2)) →
      (∀a∈P,a∉boxAround (l,k) H ∧ a∉boxAround (h,k) H) →
      (siteLaw critical).real {u | ∃ b:Bool,
        ¬(across (D∩{z|u z=b}) P (aboveStrip l h k r) ↔
          across (D∩{z|u z=b}) P (flatSide l h k))}
        ≤ (N:ℝ)*(ε*(r+1:ℕ)/t)+2*ε :=by
  obtain ⟨K,n,M,kp,np,mp,price⟩:=polygon_panel_price ep
  refine ⟨K,n,M,kp,np,mp,fun {l h k r t H N} D P len nr big twenty scale buf far ends=>?_⟩
  let F:=sideFaces l h k r t N
  let C:=sideEnds l h k
  have p:=price (v:=t+2+r) (H:=H) F C (fun _b:Bool=>D) (fun _=>P)
    (fun _=>flatSide l h k) (fun _=>aboveStrip l h k r) id (fun _=>F) (fun _=>C)
    (fun _=>fun _ h=>h) (fun _=>fun _ h=>h) nr big twenty scale (fun _=>segment_in_strip ..)
  apply (p ?_ ?_ ?_ ?_ ?_).trans
  · have f:(F.card:ℝ)≤N:=by exact_mod_cast side_faces_count l h k r t N
    have c:(C.card:ℝ)≤2:=by exact_mod_cast side_ends_count l h k
    exact add_le_add (mul_le_mul_of_nonneg_right f (by positivity)) (mul_le_mul_of_nonneg_right c ep.le)
  · intro j x h _
    exact (literal_side_strip_cover (by omega) len h).elim (fun c=>Or.inr (Or.inl c)) (fun f=>Or.inr (Or.inr f))
  · intro j f hf z hz hu
    obtain ⟨a,b,c,lo,hi⟩:=inside_sideFace hf
    have same:f.o z=z:=by simp [PatchFace.o,a,b,orientSite]
    rw [same]
    rw [boxAround_eq_prod] at hz
    obtain ⟨⟨x₀,x₁⟩,_,y₁⟩:=hz
    have y₀:f.c.2≤z.2:=hu
    apply buf <;> omega
  · intro j f hf z hz eq
    obtain ⟨a,b,c,lo,hi⟩:=inside_sideFace hf
    have same:f.o z=z:=by simp [PatchFace.o,a,b,orientSite]
    rw [same]
    rw [boxAround_eq_prod] at hz
    obtain ⟨⟨x₀,x₁⟩,_,_⟩:=hz
    refine ⟨?_,?_,eq.trans c⟩ <;> omega
  · intro j f hf z pz
    obtain ⟨a,b,c,lo,hi⟩:=inside_sideFace hf
    have same:f.o z=z:=by simp [PatchFace.o,a,b,orientSite]
    rw [same]
    have x:=far z pz f.c.1 (by omega) (by omega)
    rw [←c] at x
    exact x
  · intro j c hc
    apply disjoint_left.mpr
    intro z zp hz
    have cs:c=(l,k) ∨ c=(h,k):=by simpa only [C,sideEnds,Finset.mem_insert,Finset.mem_singleton] using hc
    rcases cs with rfl|rfl
    · exact (ends z zp).1 hz
    exact (ends z zp).2 hz

#print axioms literal_side_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

