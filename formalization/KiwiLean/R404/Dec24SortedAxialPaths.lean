import KiwiLean.R404.Dec24OrdinaryRoundArms
import Mathlib.Data.Fin.Tuple.Sort
/-! Passage to Nolin's actual fixed cyclic color word rather than pretending
the four-open/two-closed pattern is alternating. Only 64 words are possible.
Enumerate the colored disjoint paths by the order of their *outer* landing
sites along the four sides of the oblique rhombus, counterclockwise from
the southwest corner. Nolin relaxes the colors on the two bounding rhombi. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function
open scoped ENNReal Topology
def sixTo : Fin 6 ≃ Six := (@finSumFinEquiv 4 2).symm
def rimIndex (c:Site)(t:ℕ)(v:Site) : ℤ :=
  let x:=v.1-c.1; let y:=v.2-c.2; let T:ℤ:=t
  if y= -T then x+T else if x=T then 2*T+(y+T)
    else if y=T then 4*T+(T-x) else 6*T+(T-y)
/-- The outer edge of each crossing meets the half-integer rhombus.
The doubled midpoint retains the order even when two arms use the same
uncolored outer endpoint. The triangular basis has positive orientation. -/
def landingIndex (c:Site)(t:ℕ)(v b:Site) : ℤ :=
  rimIndex (c+c) (2*t-1) (v+b)
def axialInterior (c:Site)(r t:ℕ) : Set Site := {z|r<latticeDist c z ∧ latticeDist c z<t}
structure AxialPath (c:Site)(r t:ℕ)(V:Set Site) where
  enter : Site
  first : Site
  last : Site
  leave : Site
  entering : enter∈V
  leaving : leave∈V
  entryLevel : latticeDist c enter=r
  exitLevel : latticeDist c leave=t
  entryStep : adjacent enter first
  exitStep : adjacent last leave
  traverse : Walk (V ∩ axialInterior c r t) first last

/-- Nolin (4.1), at positive inner radius. No condition on the
colour of enter or leave. Only the sites strictly between the two
rims are required to be colored. -/
def wordEvent (c:Site)(r t:ℕ)(word:Fin 6→Bool) : Set Config :=
 {ω| ∃ (V:Fin 6→Set Site)(P:∀ i,AxialPath c r t (V i)), Pairwise (Disjoint on V) ∧
   Monotone (fun i=>landingIndex c t (P i).last (P i).leave) ∧
   ∀ i z, z∈V i ∩ axialInterior c r t → ω z=word i}
/-- At criticality only an upper envelope is needed: forget the outer
order and require disjointness only strictly inside. Thus cyclic shifts
of the word and conventions about touching the two uncolored endpoints
cannot invalidate the comparison. -/
def relaxedGroup (c:Site)(r t:ℕ)(word:Fin 6→Bool) : Set Config :=
 {ω| ∃ (V:Fin 6→Set Site)(_P:∀ i,AxialPath c r t (V i)),
   Pairwise (Disjoint on (fun i=>V i∩axialInterior c r t)) ∧
   ∀ i z, z∈V i ∩ axialInterior c r t → ω z=word i}
def polyWord (s:Fin 6→Bool):Prop := (∃ i,s i=true) ∧ (∃ i,s i=false)

theorem lattice_step (c:Site){x y:Site}(h:adjacent x y) : latticeDist c y ≤ latticeDist c x+1 :=
  (latticeDist_triangle _ _ _).trans (Nat.add_le_add_left (adjacent_latticeDist_le_one h) _)

theorem clip_axial {c:Site}{r t:ℕ}{S:Set Site}{x y:Site}
  (gap:r+1<t)(w:Walk S x y)(low:latticeDist c x≤r)(high:t≤latticeDist c y) : Nonempty (AxialPath c r t S) := by
  have room:(r:ℝ)+1<(t:ℝ):=by exact_mod_cast gap
  obtain ⟨a,u,v,b,am,bm,al,bh,au,vb,walk⟩:=clip
    (d:=fun z=>(latticeDist c z:ℝ)) (e:=1)
    (fun x y h=> by exact_mod_cast lattice_step c h) room w
    (show (latticeDist c x:ℝ)≤r by exact_mod_cast low)
    (show (t:ℝ)≤latticeDist c y by exact_mod_cast high) zero_le_one
  change (latticeDist c a:ℝ)≤(r:ℝ) at al
  change (t:ℝ)≤(latticeDist c b:ℝ) at bh
  change Walk (S ∩ {z | (r:ℝ) < (latticeDist c z:ℝ) ∧ (latticeDist c z:ℝ) < (t:ℝ)}) u v at walk
  have a1:latticeDist c a≤r:=by exact_mod_cast al
  have b1:t≤latticeDist c b:=by exact_mod_cast bh
  have u1:r<latticeDist c u:=by exact_mod_cast (show (r:ℝ)<(latticeDist c u:ℝ) from walk.1.2.1)
  have v1:latticeDist c v<t:=by exact_mod_cast (show (latticeDist c v:ℝ)<(t:ℝ) from (Walk.target_mem walk).2.2)
  have a2:=lattice_step c au;have b2:=lattice_step c vb
  refine ⟨⟨a,u,v,b,am,bm,by omega,by omega,au,vb,walk.mono ?_⟩⟩
  intro z hz
  exact ⟨hz.1,by exact_mod_cast (show (r:ℝ)<(latticeDist c z:ℝ) from hz.2.1),by exact_mod_cast (show (latticeDist c z:ℝ)<(t:ℝ) from hz.2.2)⟩

theorem CrossBand.full {d:Site→ℝ}{u v:ℝ}{S:Set Site}(p:CrossBand d u v S):
    ∃ a b:Site,d a≤u ∧ v≤d b ∧ Walk S a b := by
  obtain ⟨a,x,y,b,am,bm,low,high,ax,yb,path⟩:=p
  exact ⟨a,b,low,high,((Walk.refl am).tail ax path.1.1).trans ((path.mono inter_subset_left).tail yb bm)⟩

theorem round_to_words {R u v:ℝ} (rp:0<R) (c:Site) {r t:ℕ}(gap:r+1<t)
    (inner:2*(R*u)≤(r:ℝ))(outer:2*(t:ℝ)≤R*v) :
    mixedRound R (scaledEquilateral R c) u v ⊆
      ⋃ s : {s:Fin 6→Bool // polyWord s},wordEvent c r t s.val := by
  classical
  rintro ω ⟨colors,V,ct,cf,dis,col,arms⟩
  have A (i:Six):Nonempty (AxialPath c r t (V i)) := by
    obtain ⟨a,b,low,high,path⟩ := (arms i).full
    have low':dist (scaledEquilateral R c) (scaledEquilateral R a)≤u:=by rwa [dist_comm]
    have high':v≤dist (scaledEquilateral R c) (scaledEquilateral R b):=by rwa [dist_comm]
    apply clip_axial gap path
    · have h:=(scaledEquilateral_latticeDist_comparison rp c a).1
      exact_mod_cast (show (latticeDist c a:ℝ)≤r by nlinarith only [h,inner,mul_le_mul_of_nonneg_left low' rp.le])
    · have h:=(scaledEquilateral_latticeDist_comparison rp c b).2
      exact_mod_cast (show (t:ℝ)≤latticeDist c b by nlinarith only [h,outer,mul_le_mul_of_nonneg_left high' rp.le])
  let P:=fun i=>Classical.choice (A i)
  let key:=fun i:Fin 6=>landingIndex c t (P (sixTo i)).last (P (sixTo i)).leave
  let e:Fin 6≃Six := (Tuple.sort key).trans sixTo
  let word:=fun i=>colors (e i)
  have both:polyWord word := ⟨by obtain ⟨i,ok⟩:=ct; exact ⟨e.symm i,by simpa [word] using ok⟩,
    by obtain ⟨i,ok⟩:=cf;exact ⟨e.symm i,by simpa [word] using ok⟩⟩
  apply mem_iUnion.mpr
  refine ⟨⟨word,both⟩,fun i=>V (e i),fun i=>P (e i),?_,?_,?_⟩
  · intro i j ne;exact dis (e.injective.ne ne)
  · exact Tuple.monotone_sort key
  · intro i z hz;exact col _ _ hz.1

theorem words_to_round {R u v:ℝ} (rp:0<R) (c:Site) {r t:ℕ}
    (inner:2*((r:ℝ)+1)≤R*u)(outer:2*(R*v)≤(t:ℝ)-1)(room:u+R⁻¹<v)
    (s:{s:Fin 6→Bool//polyWord s}) :
    relaxedGroup c r t s.val ⊆ mixedRound R (scaledEquilateral R c) u v := by
  rintro ω ⟨V,P,dis,col⟩
  let e:=sixTo.symm
  let W:=fun i:Six=>V (e i) ∩ axialInterior c r t
  refine ⟨fun i=>s.val (e i),W,?_,?_,?_,?_,?_⟩
  · obtain ⟨i,h⟩:=s.2.1;exact ⟨e.symm i,by simpa using h⟩
  · obtain ⟨i,h⟩:=s.2.2;exact ⟨e.symm i,by simpa using h⟩
  · intro i j ne
    exact dis (e.injective.ne ne)
  · intro i z hz;exact col _ _ hz
  · intro i
    let a:=P (e i)
    apply clip (fun _ _ h=>adjacent_dist_scaledEquilateral_le rp _ h) room a.traverse _ _ (inv_nonneg.mpr rp.le)
    · apply (mul_le_mul_iff_right₀ rp).mp
      rw [dist_comm]
      have h:latticeDist c a.first≤r+1:=by simpa only [a.entryLevel] using lattice_step c a.entryStep
      have hh:=(scaledEquilateral_latticeDist_comparison rp c a.first).2
      have hn:(latticeDist c a.first:ℝ)≤(r:ℝ)+1:=by exact_mod_cast h
      linarith only [hh,hn,inner]
    · apply (mul_le_mul_iff_right₀ rp).mp
      rw [dist_comm]
      have h:t≤latticeDist c a.last+1:=by simpa only [a.exitLevel] using lattice_step c a.exitStep
      have hh:=(scaledEquilateral_latticeDist_comparison rp c a.last).1
      have hn:(t:ℝ)≤(latticeDist c a.last:ℝ)+1:=by exact_mod_cast h
      linarith only [hn,hh,outer]
#print axioms round_to_words
#print axioms words_to_round
end KiwiLean.R404.Triangular.OrdinaryArms
