import FengWangKac.BoltzmannFisherGain

/-! # The differentiated collision integral tested against a velocity dependent vector -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

theorem direction_choice (z : Velocity) : ∃ r : ℝ, ∃ ξ : Velocity, ‖ξ‖ = 1 ∧ z = r • ξ := by
  by_cases h : z = 0
  · exact ⟨0,pole,unit_norm _,by rw [h,zero_smul]⟩
  have hp := norm_pos_iff.mpr h
  exact ⟨‖z‖,‖z‖⁻¹ • z,by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    inv_mul_cancel₀ hp.ne'],(smul_inv_smul₀ hp.ne' z).symm⟩

theorem testing_spin (hf : Datum f C a L) (hγ : VerySoft γ) (hθ : FoldAngle θ)
    (v : Velocity) (hξ : ‖ξ‖ = 1) (he : φ v = r • ξ) (ψ : Velocity → ℝ) :
    (∫ x, samplesAt (testing γ f φ ψ) v (x,θ) ∂spinLaw γ) =
      ψ v * rayAverage γ (scattering f θ) v +
        r * rayAverage γ (fixed (scattering f θ) ξ) v := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have h := scattering_decay hf.smooth hj hθ
  rw [h.first_transfer (scattering_zero f θ) hγ v hξ]
  refine (rayAggregate γ v (h.integrable hγ v)
    (h.moving_int (scattering_zero f θ) hγ v hξ) (fun x hx => ?_)).2
  change ⟪response γ f (before (hit v x θ)) (after (hit v x θ)),φ v⟫_ℝ +
    massChange f (hit v x θ) * ψ v = _
  rw [he,real_inner_smul_right,hit_change hf.density v hx,hit_derivative hf γ v ξ hx]
  ring

theorem testing_angle (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff) (hγ : VerySoft γ)
    (v : Velocity) (φ : Velocity → Velocity) (ψ : Velocity → ℝ) :
    (∫ θ, ∫ x, samplesAt (testing γ f φ ψ) v (x,θ) ∂spinLaw γ ∂angleMeasure b) =
      ψ v * Q (full b γ) f f v + fderiv ℝ (Q (full b γ) f f) v (φ v) := by
  letI := hc.angleFinite
  obtain ⟨r,ξ,hξ,he⟩ := direction_choice (φ v)
  obtain ⟨M,h,_⟩ := scattering_families hf hb
  obtain ⟨hi,hd⟩ := h.direction hγ v ξ
  rw [operator_mean hf hb hc hγ,he,map_smul,smul_eq_mul,hd]
  exact (angle_aggregate (h.angle_int hγ v) hi
    ((angleMeasure_range hb).mono fun _ hθ => testing_spin hf hγ hθ v hξ he ψ)).2

end Fisher

end FengWangKac.Boltzmann
