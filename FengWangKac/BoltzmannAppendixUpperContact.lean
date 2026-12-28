import FengWangKac.BoltzmannAppendixUpperAngle

/-! # A pointwise upper estimate independent of the angular mass at the maximum of the quotient -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem Orbit.upper_contact {b₀ : Angular} (h : Orbit b γ u T s) (hb : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (ht : t ∈ Icc (0:ℝ) T)
    (hB : ∀ y, u t y ≤ B) (hk : ∀ y, profile s (u t) y ≤ K)
    (hh : Highest s (u t) v) :
    profile s (Q (full b γ) (u t) (u t)) v ≤
      profile s (u t) v * (upperPrice γ B s K (∫ y, profile s (u t) y) * b₀.betaTwo) := by
  obtain ⟨hi,he⟩ := h.frame hb ht v
  have hp := h.profile_input ht hk
  have hf := h.background ht hB
  have hv := hf.nonneg v
  have hu := upperPrice_nonneg γ ((hf.nonneg 0).trans (hB 0))
    h.parameter.le hp.cap (integral_nonneg (μ := volume) hp.nonneg)
  have hs := (angular_expected hdom).scale
    (show 0 ≤ 2*u t v*upperPrice γ B s K (∫ y, profile s (u t) y) by positivity)
  have hh' := (integral_mono_ae hi hs.integrable
    ((angleMeasure_range hb).mono fun _ h' => hh.angle h.parameter.le hf hp h.soft h')).trans hs.le
  rw [profile,he,profile]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh'
    (by norm_num : (0:ℝ) ≤ 1/2)) (exp_pos _).le).trans_eq ?_
  ring

end Regularized
end Appendix

end FengWangKac.Boltzmann
