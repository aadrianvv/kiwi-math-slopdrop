import KiwiLean.R404.Dec23AccessibleInteriorChart
import Schoenflies.Concatenate
import Mathlib.Topology.Order.ProjIcc

/-! Optional statement-boundary adapter for Álvaro Begué's Apache-2.0
Schoenflies project, pinned to 05a43d29cde026618777db3d4e4316204ccca237.
Unlike an arbitrary whole arc, every trimmed arc used here has actual
straight access segments at both endpoints. -/
noncomputable section
namespace KiwiLean.R404.GPSArc
open Set Function Topology Real Schoenflies

def schoenfliesCartesianChart (c : Plane) : Plane ≃ₜ ℝ × ℝ where
  toFun x := (x 0-c 0,x 1-c 1)
  invFun x := WithLp.toLp 2 ![x.1+c 0,x.2+c 1]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext <;> simp
  continuous_toFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub continuous_const).prodMk ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).sub continuous_const)
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : ℝ × ℝ => x.1 + c 0)
      exact continuous_fst.add continuous_const
    · change Continuous (fun x : ℝ × ℝ => x.2 + c 1)
      exact continuous_snd.add continuous_const

theorem genuineArc (f:C(unitInterval,Plane)) (fi:Injective f):
    IsArcBetween (range f) (f 0) (f 1):=by
  let L:=projIcc (0:ℝ) 1 zero_le_one
  have E (t:unitInterval):L t.val=t:=projIcc_of_mem zero_le_one t.property
  refine ⟨f ∘ L,(f.continuous.comp continuous_projIcc).continuousOn,?_,?_,?_,?_⟩
  · intro t ht u hu eq
    exact congrArg Subtype.val (fi ((congrArg f (E ⟨t,ht⟩)).symm.trans
      (eq.trans (congrArg f (E ⟨u,hu⟩)))))
  · ext z;constructor
    · rintro ⟨x,_,rfl⟩;exact mem_range_self (L x)
    · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,congrArg f (E x)⟩
  · exact congrArg f (E 0)
  · exact congrArg f (E 1)

theorem genuineLoop {f:C(unitInterval,Plane)} (fi:Injective f) (r:ReturnArc f):
    IsJordanCurve (range (doubleArc f r.arc)):=by
  have sets:range (doubleArc f r.arc)=range f∪range r.arc:=by
    ext x;constructor
    · rintro ⟨t,rfl⟩;cases t with
      | inl t=>exact Or.inl ⟨t,rfl⟩
      | inr t=>exact Or.inr ⟨t,rfl⟩
    · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
      · exact ⟨Sum.inl t,rfl⟩
      · exact ⟨Sum.inr t,rfl⟩
  rw [sets]
  have rev:IsArcBetween (range r.arc) (f 1) (f 0):=by
    rw [r.left,r.right]
    exact (genuineArc r.arc r.injective).reverse
  apply Schoenflies.IsJordanCurve.of_two_arcs (genuineArc f fi) rev
  rintro z ⟨s,rfl⟩ ⟨t,eq⟩
  rcases r.separate _ _ eq.symm with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl rfl
  · exact Or.inr rfl


#print axioms genuineArc
#print axioms genuineLoop
end KiwiLean.R404.GPSArc
end
