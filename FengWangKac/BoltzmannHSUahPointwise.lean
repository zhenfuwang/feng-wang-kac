import FengWangKac.BoltzmannHSUahIntegral

/-! # The eventwise chain rule for entropy production -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



variable {H J₁ U₁ V₁ Y Z₁ Y₀ Z₀ d₁ Φ Ψ : ℝ → ℝ} {r₀ : ℝ}

open Appendix.Regularized
variable {P₀ P₁ : Event → ℝ} {P₂ : Velocity → Prop} {seq : ℕ → Velocity → ℝ}

def pairVelocity (q f : Velocity → ℝ) (p : Pair) :=
  q p.1 * f p.2 + f p.1 * q p.2

def jumpDeriv (q f : Velocity → ℝ) (x : Event) :=
  pairVelocity q f (after x) - pairVelocity q f (before x)

def changeRate (q f : Velocity → ℝ) (x : Event) :=
  1/4 * (jumpDeriv q f x * jumpAt (logDensity f) x +
    difference f x * jumpAt (fun v => q v / f v) x)

def symmetrize (P : Event → ℝ) (x : Event) :=
  -(1/4:ℝ) * ((P x + P (exchange x)) + (P (reversal x) + P (exchange (reversal x))))

theorem physical_eq (f : Velocity → ℝ) (x : Event) :
    StrongLimit.physical f x = 1/4 * (difference f x * jumpAt (logDensity f) x) := by
  simp only [StrongLimit.physical,StrongLimit.paired,StrongLimit.logarithmic,entropySlope,
    difference,product,before_exchange,after_exchange,before_reverse,after_reverse,
    Prod.fst_swap,Prod.snd_swap,jumpAt,logDensity]
  ring

theorem changeRate_sym (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Event) :
    changeRate (flux b γ f) f x = symmetrize (rawTerm b γ f) x := by
  simp only [changeRate,symmetrize,rawTerm,driftTerm,driver,productTerm,score,jumpDeriv,pairVelocity,
    difference,product,before_exchange,after_exchange,before_reverse,after_reverse,
    Prod.fst_swap,Prod.snd_swap,jumpAt,logDensity]
  ring

theorem pointwise_chain (x : Event)
    (h₁ : Section b γ u s t (before x).1) (h₂ : Section b γ u s t (before x).2)
    (h₃ : Section b γ u s t (after x).1) (h₄ : Section b γ u s t (after x).2) :
    StrongLimit.physical (u t) x - StrongLimit.physical (u s) x =
      ∫ r in Ioc s t, symmetrize (rawTerm b γ (u r)) x := by
  let U := path b γ u s
  let Q (r : ℝ) := flux b γ (u r)
  have hF : Primitive (fun r => difference (U r) x)
      (fun r => jumpDeriv (Q r) (U r) x) s t :=
    (h₃.integral.mul h₄.integral).sub (h₁.integral.mul h₂.integral)
  have hL : Primitive (fun r => jumpAt (logDensity (U r)) x)
      (fun r => jumpAt (fun v => Q r v / U r v) x) s t :=
    ((h₃.integral.log h₃.positive).add (h₄.integral.log h₄.positive)).sub
      ((h₁.integral.log h₁.positive).add (h₂.integral.log h₂.positive))
  have hE : Primitive (fun r => StrongLimit.physical (U r) x)
      (fun r => changeRate (Q r) (U r) x) s t :=
    ((hF.mul hL).scale (1/4)).congr (fun r => (physical_eq (U r) x).symm) (fun _ => rfl)
  have hleft : StrongLimit.physical (U s) x = StrongLimit.physical (u s) x := by
    simp only [physical_eq,U,difference,jumpAt,logDensity,product,h₁.left,h₂.left,h₃.left,h₄.left]
  have hright : StrongLimit.physical (U t) x = StrongLimit.physical (u t) x := by
    simp only [physical_eq,U,difference,jumpAt,logDensity,product,h₁.right,h₂.right,h₃.right,h₄.right]
  rw [← hleft,← hright,hE.integral,intervalIntegral.integral_of_le hE.ordered]
  refine integral_congr_ae ?_
  filter_upwards [h₁.ae,h₂.ae,h₃.ae,h₄.ae] with r e₁ e₂ e₃ e₄
  rw [← changeRate_sym]
  simp only [changeRate,Q,U,jumpDeriv,pairVelocity,difference,product,jumpAt,logDensity,
    e₁,e₂,e₃,e₄]

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
