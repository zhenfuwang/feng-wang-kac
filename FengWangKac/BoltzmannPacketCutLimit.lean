import FengWangKac.BoltzmannPacketCutTest
import FengWangKac.BoltzmannWeakRateLimit

/-! # Integrable radial domination of the weak cutoff observables -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}

theorem radial_rows (hc : Capped μ D) (hγ : VerySoft γ) :
    Rows (fun p => radialFactor γ (speed p)) μ (potentialCost γ D) := by
  have hm : Measurable (fun p => radialFactor γ (speed p)) :=
    (continuous_speed.measurable.pow_const γ).mul
      (continuous_speed.measurable.pow_const (2:ℕ))
  refine ⟨hm,fun v => (hc.majorant hγ v).mono (hm.norm.comp measurable_prodMk_left)
    (fun _ => norm_nonneg _) (fun w => ?_)⟩
  rw [Real.norm_of_nonneg (radialFactor_nonneg γ (speed_nonneg _))]
  exact radial_majorant hγ (v,w)

theorem cutVariation_bound (hb : b.Folded) (γ ε : ℝ) (hd : ContDiff ℝ 2 ψ)
    (hA : Curvature ψ A) (p : Pair) :
    ‖cutVariation b γ ε ψ p‖ ≤ A*b.betaTwo*radialFactor γ (speed p) := by
  have ha := hA.nonneg
  have hp := radialFactor_nonneg γ (speed_nonneg p)
  rw [cutVariation]
  split_ifs
  · exact (variation_norm (angleCut_folded hb ε) γ hd hA p).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Angular.beta_mono (angleCut_le b ε)) ha) hp)
  rw [norm_zero]
  exact mul_nonneg (mul_nonneg ha b.second_pos.le) hp

theorem cutVariation_limit (hb : b.Folded) (hγ : VerySoft γ) (hd : ContDiff ℝ 2 ψ)
    (hA : Curvature ψ A) (p : Pair) :
    Tendsto (fun ε => cutVariation b γ ε ψ p) (𝓝[>] (0:ℝ)) (𝓝 (variation b γ ψ p)) := by
  rcases (speed_nonneg p).eq_or_lt with hz|hp
  · have hg : γ ≠ 0 := by linarith only [hγ.2]
    simp [cutVariation,variation,← hz,Real.zero_rpow hg]
  refine Tendsto.congr' ?_ ((hA.pair_limit hd hb p).const_mul (speed p ^ γ))
  filter_upwards [Ioc_mem_nhdsGT hp] with ε he
  exact (if_pos he.2 : cutVariation b γ ε ψ p = _).symm

theorem cut_mean_limit (hb : b.Folded) (hγ : VerySoft γ) (hc : Capped μ D)
    (hd : ContDiff ℝ 2 ψ) (hA : Curvature ψ A) :
    Tendsto (fun ε => meanPair (cutVariation b γ ε ψ) μ μ) (𝓝[>] (0:ℝ))
      (𝓝 (meanPair (variation b γ ψ) μ μ)) := by
  haveI := hc.probability
  have hi : Integrable (fun p => radialFactor γ (speed p)) (μ.prod μ) :=
    (radial_rows hc hγ).integrable
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (hi.const_mul (A*b.betaTwo)) ?_
  · exact Eventually.of_forall fun ε =>
      (cutVariation_meas b γ ε hd.continuous).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => ae_of_all _ (cutVariation_bound hb γ ε hd hA)
  exact ae_of_all _ (cutVariation_limit hb hγ hd hA)

end Packets

end FengWangKac.Boltzmann
