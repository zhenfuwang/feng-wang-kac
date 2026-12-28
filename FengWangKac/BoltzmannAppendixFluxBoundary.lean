import FengWangKac.BoltzmannAppendixFluxDerivative

/-! # Vanishing of both boundary terms in radial integration by parts -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

structure Damped (Φ : RayField) (v : Velocity) : Prop where
  small : ∃ M, ∀ x : Spin, 0 < x.1 → |Φ (node v x)| ≤ M*x.1
  large : ∃ M, ∀ x : Spin, 0 < x.1 → |Φ (node v x)| ≤ M/x.1

theorem potential_norm (γ : ℝ) (v : Velocity) (hξ : ‖ξ‖ = 1) (hr : 0 < r)
    (hh : ∀ F : Frame, |Φ (node v (r,F))| ≤ M) :
    ‖potentialFlux Φ γ v ξ r‖ ≤ r^(γ+2) * M := by
  rw [potentialFlux,if_neg hr.ne',norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
  refine (norm_integral_le_of_norm_le (integrable_const M) ?_).trans_eq
    (by simp)
  filter_upwards with F
  rw [flux,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (unit_inner hξ (ray_norm F))).trans (hh F)

@[simp] theorem flux_zero (Φ : RayField) (γ : ℝ) (v ξ : Velocity) :
    potentialFlux Φ γ v ξ 0 = 0 := by simp [potentialFlux]

theorem Damped.origin (h : Damped Φ v) (hγ : VerySoft γ) (hξ : ‖ξ‖ = 1) :
    ContinuousWithinAt (potentialFlux Φ γ v ξ) (Ici 0) 0 := by
  obtain ⟨M,hM⟩ := h.small
  have he : 0 < γ+2+1 := by linarith only [hγ.1]
  have ht := ((Real.continuousAt_rpow_const 0 _ (Or.inr he.le)).continuousWithinAt
    (s := Ici (0:ℝ))).tendsto.const_mul M
  simp only [Real.zero_rpow he.ne',mul_zero] at ht
  rw [ContinuousWithinAt,flux_zero,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  rcases (show 0 ≤ r from hr).eq_or_lt with hh|hh
  · subst r
    simp [Real.zero_rpow he.ne']
  refine (potential_norm (M := M*r) γ v hξ hh (fun F => hM (r,F) hh)).trans_eq ?_
  rw [Real.rpow_add_one hh.ne']
  ring

theorem Damped.infinity (h : Damped Φ v) (hγ : VerySoft γ) (hξ : ‖ξ‖ = 1) :
    Tendsto (potentialFlux Φ γ v ξ) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := h.large
  have ht : Tendsto (fun r : ℝ => M/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have hp := zero_lt_one.trans_le hr
  have hn := (abs_nonneg _).trans (hM (r,1) hp)
  exact (potential_norm (M := M/r) γ v hξ hp (fun F => hM (r,F) hp)).trans
    (mul_le_of_le_one_left hn (Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith only [hγ.2])))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
