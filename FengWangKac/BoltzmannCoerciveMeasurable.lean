import FengWangKac.BoltzmannCoercivePolynomial

/-! # Measurability and integrability of the symmetric entropy density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

theorem density_measurable (hm : Measurable f) (hn : Measurable g) :
    Measurable (density f g) :=
  (hm.sub hn).mul (hm.log.sub hn.log)

theorem density_int (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hm : Measurable f) (hn : Measurable g) : Integrable (density f g) := by
  refine ((gaussian_power 1 hf.decay).const_mul (C*logCost c C A)).mono'
    (density_measurable hm hn).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (density_nonneg hf hg v),pow_one]
  refine (density_le hf hg v).trans_eq ?_
  unfold bell linearEnergy
  ring

theorem cost_measurable (hm : Measurable f) : Measurable (cost f) := by
  have h : Measurable (product f f) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hu : Measurable (fun e => product f f (before e)) := h.comp measurable_fst
  have hv : Measurable (fun e => product f f (after e)) := h.comp continuous_outgoing.measurable
  exact (continuous_speed.measurable.comp measurable_fst).mul ((hv.sub hu).mul (hv.log.sub hu.log))

theorem speed_pair (p : Pair) : speed p ≤ pairSize p := by
  unfold pairSize
  nlinarith only [speed_sq p,sq_nonneg (speed p-1)]

end HardRelaxation

end FengWangKac.Boltzmann
