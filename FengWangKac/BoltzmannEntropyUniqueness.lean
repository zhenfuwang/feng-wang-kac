import FengWangKac.BoltzmannSoftRemoval
import FengWangKac.NormalizedMarginal
import FengWangKac.LandauMarginalUniqueness

/-! # Uniqueness by comparing two vanishing entropy estimates -/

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

theorem common_entropy_triangle (hn : 1 ≤ n) (hf : PositiveDensity f) (hq : PositiveDensity q)
    (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hQ : EntropyPair F (tensorDensity q)) :
    (∫ x : Configuration 1, |tensorDensity f x - tensorDensity q x|) ≤
      √(2*normalizedEntropy F (tensorDensity f)) + √(2*normalizedEntropy F (tensorDensity q)) := by
  have hi := marginalDensity_integrable hn hF.integrable_left
  have jf := tensorDensity_integrable (N := 1) hf.integrable
  have jq := tensorDensity_integrable (N := 1) hq.integrable
  have i₁ : Integrable (fun x => |marginalDensity hn F x - tensorDensity f x|) := (hi.sub jf).abs
  have i₂ : Integrable (fun x => |marginalDensity hn F x - tensorDensity q x|) := (hi.sub jq).abs
  have hb := add_le_add (hs.sharp_pinsker hF hf one_pos hn) (hs.sharp_pinsker hQ hq one_pos hn)
  rw [Nat.cast_one,mul_one,← integral_add i₁ i₂] at hb
  refine (integral_mono (jf.sub jq).abs (i₁.add i₂) ?_).trans hb
  intro x
  simpa only [abs_sub_comm (tensorDensity f x) (marginalDensity hn F x)] using
    abs_sub_le (tensorDensity f x) (marginalDensity hn F x) (tensorDensity q x)

theorem eq_of_common_entropies (hf : PositiveDensity f) (hq : PositiveDensity q)
    (cf : Continuous f) (cq : Continuous q) (K D : ℝ)
    (h : ∀ n : ℕ, 2 ≤ n → ∃ F : Configuration n → ℝ, ExchangeableDensity F ∧
      EntropyPair F (tensorDensity f) ∧ normalizedEntropy F (tensorDensity f) ≤ (n:ℝ)⁻¹*K ∧
      EntropyPair F (tensorDensity q) ∧ normalizedEntropy F (tensorDensity q) ≤ (n:ℝ)⁻¹*D) :
    f = q := by
  have hl (C : ℝ) : Tendsto (fun n : ℕ => √(2*((n:ℝ)⁻¹*C))) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,sqrt_zero] using
      (((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const C).const_mul 2).sqrt
  have he : (∫ x : Configuration 1, |tensorDensity f x - tensorDensity q x|) ≤ 0 := by
    rw [← zero_add (0:ℝ)]
    refine ge_of_tendsto ((hl K).add (hl D)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨F,hs,hF,hf',hQ,hq'⟩ := h n hn
    exact (common_entropy_triangle (by omega) hf hq hs hF hQ).trans
      (add_le_add (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf' two_pos.le))
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq' two_pos.le)))
  have hi := ((tensorDensity_integrable (N := 1) hf.integrable).sub
    (tensorDensity_integrable hq.integrable)).abs
  have hz := (integral_eq_zero_iff_of_nonneg (fun x =>
    abs_nonneg (tensorDensity f x - tensorDensity q x)) hi).mp
    (he.antisymm (integral_nonneg fun _ => abs_nonneg _))
  have hae : tensorDensity (N := 1) f =ᵐ[volume] tensorDensity q := by
    filter_upwards [hz] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  have hc {g : Velocity → ℝ} (hg : Continuous g) : Continuous (tensorDensity (N := 1) g) :=
    continuous_finset_prod _ fun i _ => hg.comp (continuous_apply i)
  funext v
  simpa [tensorDensity] using congrFun (Measure.eq_of_ae_eq hae (hc cf) (hc cq)) (fun _ => v)

end FengWangKac.Boltzmann
