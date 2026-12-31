import FengWangKac.BoltzmannHSEbcPower

/-! # Local inverse powers via the mass on a second set -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

variable {E : Set Velocity}

theorem split_integral (hf : Density f) (hμ : 0 < μ) (hs : 0 < s)
    (hi : Expected (volume.restrict (closedBall x s)) (kernel f x μ) B)
    (hm : (∫ v in E, f v) ≤ M) :
    Expected (volume.restrict E) (kernel f x μ) (B + s^(-μ)*M) := by
  let W := (closedBall x s).indicator (kernel f x μ)
  have hki : IntegrableOn (kernel f x μ) (closedBall x s) volume := hi.integrable
  have hw : Integrable W := hki.integrable_indicator measurableSet_closedBall
  have h₁ : Expected (volume.restrict E) W B := by
    refine ⟨hw.integrableOn,le_trans (setIntegral_le_integral hw (ae_of_all _
      (indicator_nonneg (fun v _ => kernel_nn hf x μ v)))) ?_⟩
    unfold W
    rw [integral_indicator measurableSet_closedBall]
    exact hi.le
  have h₂ : Expected (volume.restrict E) f M := ⟨hf.integrable.integrableOn,hm⟩
  refine (h₁.add (h₂.scale (by positivity : 0 ≤ s^(-μ)))).mono
    (kernel_meas hf _ _) (kernel_nn hf _ _) fun v => ?_
  unfold W
  by_cases hv : v ∈ closedBall x s
  · rw [indicator_of_mem hv]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hf.nonneg _))
  rw [indicator_of_notMem hv,zero_add]
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [kernel,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hs (le_of_not_ge hv) (by linarith)) (hf.nonneg _)

theorem Slice.grain (hf : Slice f ν₀ X B P) (x : Velocity) :
    BallGrowth f x 0 B 2 := by
  intro R hR _
  simpa using hf.ball x R hR

theorem Slice.kernel_small (hf : Slice f ν₀ X B P) (x : Velocity) (hr : 0 < r)
    (hm : (∫ v in E, f v) ≤ C*r^α) :
    Expected (volume.restrict E) (kernel f x (2*ν₀))
      ((invCost B 2 (2*ν₀)+C) * r^(α*(1-ν₀))) := by
  have hμ : 0 < 2*ν₀ := by linarith [hf.positive]
  have ha : 2*ν₀ < 2 := by linarith [hf.below]
  have hs : 0 < r^(α/2) := by positivity
  have hi := (Slice.grain hf x).inside hf.basic (zero_le_one.trans hf.one)
    hμ ha hs
  refine (split_integral hf.basic hμ hs hi hm).trans ?_
  rw [← Real.rpow_mul hr.le,← Real.rpow_mul hr.le,
    mul_left_comm _ C,← Real.rpow_add hr,
    show α/2*(2-2*ν₀) = α*(1-ν₀) by ring,
    show α/2 * -(2*ν₀)+α = α*(1-ν₀) by ring]
  exact le_of_eq (by ring)

theorem Slice.kernel_uniform (hf : Slice f ν₀ X B P) (x : Velocity) (hμ : 0 < μ)
    (ha : μ < 2) : Expected (volume.restrict E) (kernel f x μ) (invCost B 2 μ+1) := by
  have hi := (Slice.grain hf x).inside hf.basic (zero_le_one.trans hf.one) hμ ha zero_lt_one
  have hm := (setIntegral_le_integral (s := E) hf.basic.integrable
    (ae_of_all _ hf.basic.nonneg)).trans hf.basic.mass.le
  simpa using split_integral hf.basic hμ zero_lt_one hi hm

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
