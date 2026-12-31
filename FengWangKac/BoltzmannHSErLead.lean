import FengWangKac.BoltzmannHSErPenalty

/-! # The full leading collision inequality at a Hölder contact -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
def credit (b : Angular) (c A d Z h : ℝ) (v : Velocity) :=
  stripMass b d Z h * (floorCost c A * height d Z h / (sweep*HigherOrder.radius v^4))

theorem lead (hf : Background f K) (ht : TwoGaussians f c C a A)
    (hf' : Second 8 f L) (hg' : Second 8 (inc ξ g) M)
    (hg : Continuous g) (hu : ∀ w, |g w| ≤ R*Z^d)
    (hm : ∀ w, inc ξ g w ≤ inc ξ g v)
    (he : inc ξ g v = height d Z h) (hx : ‖ξ‖ ≤ h)
    (hd : Margin d) (hh : h ∈ Ioc (0:ℝ) 1) (hz : 1 ≤ Z) (hr : startCost R ≤ Z^d)
    (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (hl : γ₀ ≤ γ)
    (hb : b.Folded) (hw : Window b d W) :
    2 * Decay.collision (full b γ) (inc ξ g) f v + credit b c A d Z h v ≤
      4 * spinBudget γ₀ K 1 * W^2 * levy b d Z h := by
  have hp := height_pos (zero_lt_one.trans_le hz) hh.1 d
  have h₀ := (comparison_width hd hh hz hr hu he).1
  have hj := hw.finite hz hh h₀
  have hi := frame hg' hf' hb hγ v
  let E := floorCost c A * height d Z h / (sweep*HigherOrder.radius v^4)
  have hs : MeasurableSet (band (width d Z h)) := measurableSet_Ioc
  have h₁ := (integrableOn_const (C := E) hj).integrable_indicator hs
  have h₂ := (hw.small.const_mul (4 * height d Z h)).mul_const (spinBudget γ₀ K 1)
  have h₃ := integral_mono_ae (hi.1.add'' h₁) h₂
    ((angleMeasure_range hb).mono fun _ hs =>
      penalty_angle hf ht hf' hg' hg hu hm he hx hd hh hz hr hγ hγ₀ hl hs)
  rw [integral_add hi.1 h₁,integral_indicator hs,setIntegral_const,smul_eq_mul,
    integral_mul_const,integral_const_mul] at h₃
  rw [hi.2]
  have hK := (hf.nonneg 0).trans (hf.bound _)
  have hY := spinBudget_nonneg hK zero_le_one γ₀
  have hW := hw.positive
  have h₄ := (height_demand hd hz hh).trans (hw.demand hz hh h₀)
  refine h₃.trans ?_
  calc
    _ ≤ 4 * height d Z h * W * spinBudget γ₀ K 1 := by gcongr; exact hw.cost
    _ ≤ 4 * (W * levy b d Z h) * W * spinBudget γ₀ K 1 := by gcongr
    _ = _ := by ring


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
