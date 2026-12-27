import FengWangKac.BoltzmannPairEnvelope
import FengWangKac.BoltzmannAngularMajorant

/-! # Integrating the reflected Taylor sum against a folded angular kernel -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

variable {H : Pair → ℝ}

theorem pair_mirror_identity (ha : Axial W) (hi : Integrable (fun σ => W (p,σ)) surface)
    (hc : Continuous H) :
    W.pair.generator H p = 1/2 * ∫ σ, W (p,σ)*mirrorSum H p σ ∂surface := by
  let F := fun σ => W (p,σ)*(H (outgoing p σ)-H p)
  let R := mirror (incoming p)
  have hu := (hc.comp (continuous_outgoing_right p)).sub (continuous_const (y := H p))
  obtain ⟨C,hC⟩ := (isCompact_univ (X := Direction)).exists_bound_of_continuousOn hu.continuousOn
  have hF : Integrable F surface := by
    simpa only [F,mul_comm,Function.comp_def] using hi.bdd_mul
      hu.aestronglyMeasurable ⟨C,fun σ => hC σ (mem_univ _)⟩
  have hp := mirror_preserving (incoming p)
  have hm : Integrable (fun σ => F (R σ)) surface := hp.integrable_comp_of_integrable hF
  have he (σ : Direction) : W (p,σ)*mirrorSum H p σ = F σ + F (R σ) := by
    unfold F R
    rw [ha,mirrorSum,mul_add]
  have hR : (∫ σ, F (R σ) ∂surface) = ∫ σ, F σ ∂surface := hp.integral_comp' F
  simp_rw [he]
  simp only [Jump.generator,Jump.move,Rate.pair_target]
  change (∫ σ, F σ ∂surface) = _
  rw [integral_add hF hm,hR]
  ring

theorem pair_mirror_bound (hf : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (ha : Axial W) (hi : Integrable (fun σ => W (p,σ)) surface)
    (hc : Continuous H) (hC : 0 ≤ C)
    (he : ∀ σ, |mirrorSum H p σ| ≤ C*(1-dot (incoming p) σ)) :
    |W.pair.generator H p| ≤ 1/2 * (C * (speed p)^γ * b.betaTwo) := by
  rw [pair_mirror_identity ha hi hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hh := (b.second_integrable (incoming p)).const_mul (C*(speed p)^γ)
  have hs := rpow_nonneg (speed_nonneg p) γ
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hh ?_).trans_eq ?_
  · filter_upwards with σ
    have hh' := (hw (p,σ)).trans (full_dom b γ p σ)
    rw [norm_mul,Real.norm_of_nonneg (W.nonneg _),Real.norm_eq_abs]
    refine (mul_le_mul hh' (he σ) (abs_nonneg _) ((W.nonneg _).trans hh')).trans ?_
    unfold secondWeight
    by_cases hz : b (dot (incoming p) σ) = 0
    · rw [hz,mul_zero,mul_zero,zero_mul,mul_zero]
    have hp := mul_nonneg hs (b.nonneg (dot (incoming p) σ))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (gap_le_second (hf _ hz).1) hC) hp).trans_eq ?_
    ring
  rw [integral_const_mul,b.second_integral]

end FengWangKac.Boltzmann
