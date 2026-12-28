import FengWangKac.LandauWalkMix
import FengWangKac.LandauWalkReaction

/-! # A bounded Landau scheme with a density dependent jump length -/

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

structure Model (R : ℝ) where
  law : Law R
  field : Fin 3 → Field
  regular : ∀ i, ContDiff ℝ ∞ (field i)
  stationary : ∀ i, Stationary (field i) R
  source : Velocity → ℝ
  smooth : ContDiff ℝ ∞ source
  support : Supported source R
  range : ∀ x, source x ∈ Icc 0 (8*π)

structure Data (R B : ℝ) (f : Velocity → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : Supported f R
  range : ∀ x, f x ∈ Icc 0 B

theorem Data.nonneg (hf : Data R B f) (x : Velocity) : 0 ≤ f x := (hf.range x).1

theorem Data.bound (hf : Data R B f) (x : Velocity) : |f x| ≤ B := by
  rw [abs_of_nonneg (hf.nonneg x)]
  exact (hf.range x).2

theorem Data.mono (hf : Data R B f) (h : B ≤ K) : Data R K f :=
  ⟨hf.smooth,hf.support,fun x => ⟨hf.nonneg x,(hf.range x).2.trans h⟩⟩

def amplitude (δ : ℝ) (f : Velocity → ℝ) (w : Velocity) := √(δ*f w)

theorem amp_sq (hf : Data R B f) (hd : 0 ≤ δ) (w : Velocity) :
    amplitude δ f w ^ 2 = δ * f w := Real.sq_sqrt (mul_nonneg hd (hf.nonneg w))

theorem amp_small (hf : Data R B f) (hd : 0 ≤ δ) (hs : δ*B ≤ 1) (w : Velocity) :
    |amplitude δ f w| ≤ 1 := by
  have h := (amp_sq hf hd w).trans_le ((mul_le_mul_of_nonneg_left (hf.range w).2 hd).trans hs)
  exact abs_le.mpr ⟨by unfold amplitude; exact (by norm_num : (-1:ℝ) ≤ 0).trans (sqrt_nonneg _),
    by nlinarith⟩

def sample (W : Field) (δ : ℝ) (f : Velocity → ℝ) (w : Velocity) :=
  centered W f (amplitude δ f w) w

theorem sample_family (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (δ : ℝ) :
    Family (sample W δ f) :=
  family_centered hW hf (continuous_const.mul hf.continuous).sqrt

theorem sample_interval (hf : Data R B f) (W : Field) (δ : ℝ) (w x : Velocity) :
    sample W δ f w x ∈ Icc 0 B := by
  have hp := hf.range (shift W (amplitude δ f w) w x)
  have hm := hf.range (shift W (-amplitude δ f w) w x)
  unfold sample centered
  constructor <;> linarith [hp.1,hp.2,hm.1,hm.2]

end Walk

end Landau

end FengWangKac
