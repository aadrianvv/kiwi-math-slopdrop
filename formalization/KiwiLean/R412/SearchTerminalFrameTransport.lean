import KiwiLean.R412.PriceCheck

/-! Transport the literal target ribbon data through an ordinal carrier
bijection. The weighted ledger is preserved at every finite layer,
even when a proposed frame has invalid topology or zero lengths. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Frame
variable {X X' F Y V : Type} [Fintype F] [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X'] [Fintype V] [DecidableEq V]
    (Z : Frame X F) (e : X≃X')

def rename : Frame X' F :=
  ⟨fun g=>(Z.path g).map e,fun g x y=>Z.fee g (e.symm x) (e.symm y)⟩

omit [Fintype F] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
theorem rename_net (x y : X) (n : ℕ) :
    (Z.rename e).net (e x) (e y) n ↔ Z.net x y n := by
  constructor
  · rintro ⟨g,⟨a,b,h⟩,hf⟩
    refine ⟨g,⟨a.map e.symm,b.map e.symm,?_⟩,?_⟩
    have H:=congrArg (List.map e.symm) h
    simpa [rename,List.map_map,Function.comp_def] using H
    simpa [rename] using hf
  · rintro ⟨g,⟨a,b,h⟩,hf⟩
    refine ⟨g,⟨a.map e,b.map e,?_⟩,?_⟩
    have H:=congrArg (List.map e) h
    simpa [rename] using H
    simpa [rename] using hf

omit [Fintype F] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
theorem rename_arc (x y : X) (n : ℕ) :
    Arc (Z.rename e).net (e x) (e y) n ↔ Arc Z.net x y n := by
  exact or_congr (Z.rename_net e x y n) (Z.rename_net e y x n)

theorem rename_layer (x y : X) (n j : ℕ) :
    (e x,n) ∈ (Z.rename e).layer (e y) j ↔ (x,n)∈Z.layer y j := by
  induction j generalizing x n with
  | zero=>simp [layer,e.injective.eq_iff]
  | succ j ih=>
    rw [mem_layer,mem_layer,ih]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨z,a,b,h,hb,rfl⟩
      have E : e (e.symm z)=z:=e.apply_symm_apply z
      refine ⟨e.symm z,a,b,?_,?_,rfl⟩
      · exact (Z.rename_arc e x (e.symm z) a).mp (E.symm ▸ h)
      · exact (ih (e.symm z) b).mp (E.symm ▸ hb)
    · rintro ⟨z,a,b,h,hb,rfl⟩
      exact ⟨e z,a,b,(Z.rename_arc e x z a).mpr h,(ih z b).mpr hb,rfl⟩

theorem rename_price (x y : X) : (Z.rename e).price (e x) (e y)=Z.price x y := by
  have E : (Z.rename e).totals (e x) (e y)=Z.totals x y:=by
    ext n
    rw [mem_totals,mem_totals,←Fintype.card_congr e,Z.rename_layer]
  simp [price,E]

theorem rename_goodFees [Fintype Y] [DecidableEq Y] [DecidableEq F] (N : ℕ) :
    (Z.rename e).goodFees N=Z.goodFees N := by
  apply Bool.eq_iff_iff.mpr
  rw [goodFees_iff,goodFees_iff]
  constructor
  · rintro ⟨H,K⟩
    constructor <;> intro x y n q
    · exact H ((Z.rename_net e x y n).mpr q)
    · exact K ((Z.rename_net e x y n).mpr q)
  · rintro ⟨H,K⟩
    constructor <;> intro x y n q
    · exact H ((Z.rename_net e (e.symm x) (e.symm y) n).mp (by simpa using q))
    · exact K ((Z.rename_net e (e.symm x) (e.symm y) n).mp (by simpa using q))

open Stretch.Cone.Run
theorem rename_dominates (g : Adj V) (m : V→X) :
    (Z.rename e).dominates g (e∘m)=Z.dominates g m := by
  apply Bool.eq_iff_iff.mpr
  simp [dominates,Z.rename_price,e.injective.eq_iff]

theorem rename_measure (g : Adj V) (m : V→X) :
    (Z.rename e).measure g (e∘m)=Z.measure g m := by
  have E : (Z.rename e).slopes g (e∘m)=Z.slopes g m:=by
    simp [slopes,Z.rename_price]
  simp [measure,E]

private def renameSplit (D : Diagram Y F) (e : X≃X') (S : D.Split X) : D.Split X' where
  vertex:=⟨fun x=>e (S.vertex x),e.injective.comp S.vertex.injective⟩
  inner:=fun g=>(S.inner g).map e
  simple:=fun g=>(S.simple g).map e.injective
  fresh:=by
    intro g x hx u H
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx
    exact S.fresh g z hz u (e.injective H)
  disjoint:=by
    intro g h x hx hy
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx
    obtain ⟨w,hw,E⟩:=List.mem_map.mp hy
    exact S.disjoint g h z hz ((e.injective E) ▸ hw)
  covers:=by
    intro x
    rcases S.covers (e.symm x) with ⟨u,hu⟩|⟨g,hg⟩
    · exact .inl ⟨u,by change e (S.vertex u)=x;rw [hu,e.apply_symm_apply]⟩
    · exact .inr ⟨g,List.mem_map.mpr ⟨e.symm x,hg,e.apply_symm_apply x⟩⟩

omit [Fintype F] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
private theorem renameSplit_path (D : Diagram Y F) (e : X≃X') (S : D.Split X) (g : F) :
    (renameSplit D e S).path g=(S.path g).map e := by
  simp [renameSplit,Diagram.Split.path]

omit [Fintype F] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
private theorem renamePlaced_forward (D : Diagram Y F) (v : Y→X)
    (h : Z.Placed D v) : (Z.rename e).Placed D (e∘v) := by
  obtain ⟨S,hv,hp⟩:=h
  refine ⟨renameSplit D e S,?_,?_⟩
  · funext x
    change e (S.vertex x)=e (v x)
    rw [show S.vertex x=v x from congrFun hv x]
  · funext g
    rw [renameSplit_path,show S.path g=Z.path g from congrFun hp g]
    rfl

omit [Fintype F] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] in
theorem rename_symm : (Z.rename e).rename e.symm=Z := by
  cases Z
  simp [rename,List.map_map,Function.comp_def]

theorem rename_fixed [Fintype Y] [DecidableEq Y] [DecidableEq F] (D : Diagram Y F) (v : Y→X) :
    (Z.rename e).fixed D (e∘v)=Z.fixed D v := by
  apply Bool.eq_iff_iff.mpr
  rw [fixed_iff,fixed_iff]
  constructor
  · intro h
    have H:=renamePlaced_forward (Z.rename e) e.symm D (e∘v) h
    simpa [rename_symm,Function.comp_def] using H
  · exact renamePlaced_forward Z e D v

theorem rename_verify [Fintype Y] [DecidableEq Y] [DecidableEq F]
    (D : Diagram Y F) (v : Y→X) (g : Adj V) (m : V→X) (N : ℕ) :
    (Z.rename e).verify D (e∘v) g (e∘m) N=Z.verify D v g m N := by
  simp only [verify,Z.rename_fixed e D v,Z.rename_goodFees (Y:=Y) e N,Z.rename_dominates e g m,Z.rename_measure e g m]

#print axioms rename_verify
#print axioms rename_price
#print axioms rename_dominates
#print axioms rename_measure
end KiwiLean.R412.Routing.Frame
