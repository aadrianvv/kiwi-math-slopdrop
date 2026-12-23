import KiwiLean.R412.SearchForestGrowth
/-! An ordinary natural arithmetic expression carries its uniform fixed-host
polynomial certificate by structural induction; the exponent never depends
on the input dimension. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
structure Growing {A:Type} (s:A→ℕ) where
  read : A→ℕ
  bound : VisitGrowth s read
namespace Growing
variable {A:Type} {s:A→ℕ}
def source (s:A→ℕ) : Growing s := ⟨s,VisitGrowth.self _⟩
def constant (k:ℕ) : Growing s := ⟨fun _=>k,VisitGrowth.const _⟩
instance (n:ℕ) : OfNat (Growing s) n := ⟨constant n⟩
instance : Add (Growing s) := ⟨fun a b=>⟨fun x=>a.read x+b.read x,a.bound.add b.bound⟩⟩
instance : Mul (Growing s) := ⟨fun a b=>⟨fun x=>a.read x*b.read x,a.bound.mul b.bound⟩⟩
instance : Pow (Growing s) ℕ := ⟨fun a k=>⟨fun x=>a.read x^k,a.bound.pow k⟩⟩
end Growing
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

