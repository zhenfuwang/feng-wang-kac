import FengWangKac.LandauWalkField

/-! # The regularized integro-differential operator and sample quotients -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}

def diffusion (𝓜 : Model R) (f : Velocity → ℝ) :=
  mix (fun i => mean 𝓜.law (test (𝓜.field i) f))

def generator (𝓜 : Model R) (f : Velocity → ℝ) (x : Velocity) :=
  diffusion 𝓜 f x + reaction 𝓜.source f x

def quotient (W : Field) (δ : ℝ) (f : Velocity → ℝ) (w x : Velocity) :=
  (sample W δ f w x - f x) / δ

def rate (𝓜 : Model R) (δ : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  (step 𝓜 δ f x - f x) / δ

theorem test_cont (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (x : Velocity) :
    Continuous (fun w => test W f w x) := by
  simp_rw [test_form hf]
  have hw : Continuous (fun w => W (w,x)) :=
    hW.continuous.comp (continuous_id.prodMk continuous_const)
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (((hf.continuous.mul ((EuclideanSpace.proj i).continuous.comp hw)).mul
      ((EuclideanSpace.proj j).continuous.comp hw)).div_const _).mul continuous_const

theorem quotient_int (ρ : Law R) (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f)
    (δ : ℝ) (x : Velocity) : Integrable (fun w => quotient W δ f w x) ρ.measure :=
  (((sample_family hW hf δ).integrable ρ x).sub (integrable_const (f x))).div_const δ

theorem quotient_mean (ρ : Law R) (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f)
    (δ : ℝ) (x : Velocity) :
    mean ρ (quotient W δ f) x = (mean ρ (sample W δ f) x - f x) / δ := by
  unfold mean quotient
  rw [integral_div,integral_sub ((sample_family hW hf δ).integrable ρ x) (integrable_const _)]
  simp

end Walk

end Landau

end FengWangKac
