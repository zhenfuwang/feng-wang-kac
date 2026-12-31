import FengWangKac.BoltzmannHSLrStrong

/-! # Controlling weighted pair distances by the L1 distance and cubic norm -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus

def scale (γ : ℝ) := ∫ v, localPower γ v

theorem scale_nonneg (γ : ℝ) : 0 ≤ scale γ :=
  integral_nonneg (localPower_nonneg γ)

theorem local_right (hγ : VerySoft γ) (hf : Expected volume f B) :
    Expected volume (fun p : Pair => localPower γ (p.1-p.2) * f p.2) (scale γ * B) := by
  have hp : MeasurePreserving (fun p : Pair => (p.1-p.2,p.2)) volume volume :=
    measurePreserving_sub_prod _ _
  have hi := hγ.localPower_integrable.mul_prod hf.integrable
  refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi,
    (integral_preserving hp hi.aestronglyMeasurable).trans_le ?_⟩
  rw [Measure.volume_eq_prod,integral_prod_mul]
  exact mul_le_mul_of_nonneg_left hf.le (scale_nonneg γ)

theorem local_left (hγ : VerySoft γ) (hf : Expected volume f B) :
    Expected volume (fun p : Pair => localPower γ (p.1-p.2) * f p.1) (scale γ * B) := by
  have hh := Fisher.Temporal.reverse (local_right hγ hf)
  have he (p : Pair) : localPower γ (p.2-p.1) = localPower γ (p.1-p.2) := by
    unfold localPower
    rw [norm_sub_rev]
  simpa only [Prod.fst_swap,Prod.snd_swap,he] using hh

theorem mixed_scalar (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) :
    x * y ≤ r⁻¹ * x + r * (x^3 + y^3) := by
  rcases le_total y r⁻¹ with h|h
  · exact (mul_comm x y).le.trans ((mul_le_mul_of_nonneg_right h hx).trans
      (le_add_of_nonneg_right (by positivity)))
  have ht : 1 ≤ y * r := (inv_le_iff_one_le_mul₀ hr).mp h
  have hh : x * y^2 ≤ x^3 + y^3 := by
    rcases le_total x y with h₁|h₁
    · nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg y),pow_nonneg hx 3]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h₁ 2) hx,pow_nonneg hy 3]
  nlinarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hx hy),
    mul_le_mul_of_nonneg_left hh hr.le,mul_nonneg (inv_nonneg.mpr hr.le) hx]

theorem radial_scalar (hγ : VerySoft γ) (p : Pair) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 < r) :
    speed p ^ γ * (x*y) ≤ x*y + (r⁻¹ * (localPower γ (p.1-p.2) * x) +
      r * (localPower γ (p.1-p.2) * x^3 + localPower γ (p.1-p.2) * y^3)) := by
  have h := localPower_nonneg γ (p.1-p.2)
  rcases lt_or_ge (speed p) 1 with hs|hs
  · have he : speed p ^ γ = localPower γ (p.1-p.2) :=
      (Set.indicator_of_mem (show ‖p.1-p.2‖ ∈ Iio (1:ℝ) from hs) (fun r : ℝ => r ^ γ)).symm
    rw [he]
    have hu := mul_le_mul_of_nonneg_left (mixed_scalar hx hy hr) h
    linarith only [hu,mul_nonneg hx hy]
  have hn : speed p ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith [hγ.2])
  exact (mul_le_of_le_one_left (mul_nonneg hx hy) hn).trans (le_add_of_nonneg_right
    (by positivity))

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
