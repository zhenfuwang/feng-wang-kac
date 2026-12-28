import FengWangKac.BoltzmannSphereFlux

/-! # Exchange and reversal of the tested hard sphere flux -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

def bothTests (f ψ : Velocity → ℝ) (e : Event) :=
  tested f ψ e + tested f ψ (exchange e)

theorem change_eq (f ψ : Velocity → ℝ) (e : Event) :
    collisionChange ψ e * flux f e = -(bothTests f ψ e + bothTests f ψ (reversal e)) := by
  simp only [bothTests,tested,collisionChange,flux_exchange,flux_reverse,
    before_exchange,before_reverse,Prod.fst_swap]
  ring

theorem flux_change (hf : TwoGaussians f c C a A) (hm : Measurable f)
    (h : QuadraticTest ψ K) :
    (∫ e, collisionChange ψ e * flux f e ∂events) = -4 * ∫ e, tested f ψ e ∂events := by
  have hi := tested_int hf hm h
  have hj : Integrable (fun e => tested f ψ (exchange e)) events :=
    exchange_preserving.integrable_comp_of_integrable hi
  have hb : Integrable (bothTests f ψ) events := hi.add hj
  have hr : Integrable (fun e => bothTests f ψ (reversal e)) events :=
    reversal_preserving.integrable_comp_of_integrable hb
  have he : (∫ e, tested f ψ (exchange e) ∂events) = ∫ e, tested f ψ e ∂events :=
    exchange_preserving.integral_comp' _
  have hd : (∫ e, bothTests f ψ (reversal e) ∂events) = ∫ e, bothTests f ψ e ∂events :=
    reversal_preserving.integral_comp' _
  simp_rw [change_eq]
  rw [integral_neg,integral_add hb hr,hd]
  unfold bothTests
  rw [integral_add hi hj,he]
  ring

end HardRelaxation

end FengWangKac.Boltzmann
