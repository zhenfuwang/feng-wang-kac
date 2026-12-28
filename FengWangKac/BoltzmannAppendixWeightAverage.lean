import FengWangKac.BoltzmannAppendixWeightKick

/-! # An angular second moment estimate for the reversed observable -/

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

theorem dual_samples (s : ℝ) (h : Velocity → ℝ) (v : Velocity) (θ : ℝ)
    {x : Spin} (hx : 0 < x.1) :
    samplesAt (dual s h) v (x,θ) =
      (gauss s (partner v x-kick θ x) - gauss s (partner v x)) * (h v*h (partner v x)) := by
  change (gauss s (outgoing (v,(draw v θ x).1) (draw v θ x).2).2 -
    gauss s (draw v θ x).1) * (h v*h (draw v θ x).1) = _
  rw [draw_outgoing v θ hx,draw_partner]

theorem dual_angle (hh : Input h K) (hs : 0 ≤ s) (hγ : VerySoft γ) (ht : FoldAngle θ)
    (hi : Integrable (fun x => samplesAt (dual s h) v (x,θ)) (spinLaw γ)) :
    (∫ x, samplesAt (dual s h) v (x,θ) ∂spinLaw γ) ≤
      h v * (massPrice s * momentCost γ K (∫ y, h y)) * sin θ^2 := by
  obtain ⟨hj,he⟩ := transverse_average hh hs hγ ht v
  have hp := (hh.moment hγ v).scale (mul_nonneg (mul_nonneg
    (hh.nonneg v) (massPrice_nonneg hs)) (sq_nonneg (sin θ)))
  have hu := integral_mono_ae (hi.add'' hj) hp.integrable
  rw [integral_add hi hj,he,add_zero] at hu
  refine (hu ?_).trans (hp.le.trans_eq (by ring))
  filter_upwards [spinLaw_pos γ] with x hx
  rw [dual_samples s h v θ hx,transverseTest,← add_mul]
  exact (mul_le_mul_of_nonneg_right (kick_residual hs ht (partner v x) x)
    (mul_nonneg (hh.nonneg _) (hh.nonneg _))).trans_eq (by ring)

theorem dual_bound {b₀ : Angular} (hh : Input h K) (hs : 0 ≤ s)
    (hγ : VerySoft γ) (hb : b.Folded) (hdom : angleMeasure b ≤ angleMeasure b₀)
    (hi : Integrable (dual s h) (full b γ).law) :
    (∫ z, dual s h z ∂(full b γ).law) ≤
      (∫ y, h y) * (massPrice s * momentCost γ K (∫ y, h y) * b₀.betaTwo) := by
  have hm := dual_meas s hh.continuous
  have hs' := massPrice_nonneg hs
  have hc := momentCost_nonneg γ hh.cap (integral_nonneg (μ := volume) hh.nonneg)
  rw [← integral_nested hi,← integral_mul_const]
  refine integral_mono_ae (nested_int hi) (hh.integrable.mul_const _) ?_
  filter_upwards [((law_criterion _ _).mp hi).prod_right_ae] with v hv
  have hu := (impact_integrable b γ v (section_measurable hm v)).mpr hv
  have he := impact_integral b γ v (section_measurable hm v)
  rw [integral_prod_symm _ hu] at he
  have hv' := hh.nonneg v
  have hd := (angular_expected hdom).scale
    (show 0 ≤ h v * (massPrice s * momentCost γ K (∫ y, h y)) by positivity)
  refine (integral_prod _ hv).symm.trans_le (he.symm.trans_le ?_)
  refine (integral_mono_ae hu.integral_prod_right hd.integrable ?_).trans
    (hd.le.trans_eq (by ring))
  filter_upwards [angleMeasure_range hb,hu.prod_left_ae] with θ ht hi'
  exact dual_angle hh hs hγ ht hi'

end Regularized
end Appendix

end FengWangKac.Boltzmann
