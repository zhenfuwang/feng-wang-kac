import FengWangKac.BoltzmannPacketCenters

/-! # The law of offsets, with packet weight included in its mass -/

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

def longLaw (R : ℝ) (μ : Measure Velocity) :=
  (μ.prod (centers R)).map (fun x => longPoint x.2 x.1)

def shortLaw (R : ℝ) (μ : Measure Velocity) := μ.map (shortPoint R)

theorem long_meas : Measurable (fun x : Velocity × ℝ => longPoint x.2 x.1) :=
  (continuous_axis.measurable.comp measurable_snd).add measurable_fst

theorem short_meas (R : ℝ) : Measurable (shortPoint R) := measurable_const.add measurable_id

instance long_finite (R : ℝ) (μ : Measure Velocity) [IsFiniteMeasure μ] :
    IsFiniteMeasure (longLaw R μ) := Measure.isFiniteMeasure_map _ _

instance short_finite (R : ℝ) (μ : Measure Velocity) [IsFiniteMeasure μ] :
    IsFiniteMeasure (shortLaw R μ) := Measure.isFiniteMeasure_map _ _

structure Offsets (μ : Measure Velocity) (R M : ℝ) : Prop where
  finite : IsFiniteMeasure μ
  positive : 0 < M
  small : ∀ᵐ v ∂μ, ‖v‖ ≤ R/500
  mass : μ.real univ ≤ M * packetMass R
  moment : (∫ v, ‖v‖ ∂μ) ≤ M * packetMass R / R

theorem packetMass_pos (R : ℝ) : 0 < packetMass R := exp_pos _

theorem Offsets.integrable (h : Offsets μ R M) : Integrable (fun v => ‖v‖) μ := by
  haveI := h.finite
  exact Integrable.mono' (integrable_const (R/500)) continuous_norm.aestronglyMeasurable
    (h.small.mono fun v hv => by simpa only [Real.norm_of_nonneg (norm_nonneg v)] using hv)

theorem long_set_meas (R : ℝ) : MeasurableSet {v | ∃ s ∈ segment R, Near R s v} := by
  have h : {v | ∃ s ∈ segment R, Near R s v} =
      (fun x : Velocity × ℝ => longPoint x.2 x.1) ''
        (Metric.closedBall (0:Velocity) (R/500) ×ˢ segment R) := by
    ext v
    constructor
    · rintro ⟨s,hs,hv⟩
      exact ⟨(v-axis s,s),⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hv,hs⟩,
        by simp [longPoint]⟩
    rintro ⟨⟨ξ,s⟩,⟨hξ,hs⟩,rfl⟩
    exact ⟨s,hs,long_near s (by simpa only [Metric.mem_closedBall,dist_zero_right] using hξ)⟩
  rw [h]
  exact (((isCompact_closedBall _ _).prod isCompact_Icc).image
    ((continuous_axis.comp continuous_snd).add continuous_fst)).measurableSet

theorem Offsets.long (h : Offsets μ R M) :
    ∀ᵐ v ∂longLaw R μ, ∃ s ∈ segment R, Near R s v := by
  haveI := h.finite
  apply (ae_map_iff long_meas.aemeasurable (long_set_meas R)).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.small,Measure.quasiMeasurePreserving_snd.ae (centers_ae R)]
    with p hp hs
  exact ⟨p.2,hs,long_near _ hp⟩

theorem Offsets.short (h : Offsets μ R M) : ∀ᵐ v ∂shortLaw R μ, Near R (-R) v := by
  apply (ae_map_iff (short_meas R).aemeasurable (show MeasurableSet {v | Near R (-R) v} from
    measurableSet_le (show Measurable (fun v => ‖v-axis (-R)‖) by fun_prop) measurable_const)).mpr
  exact h.small.mono fun _ hv => short_near hv

theorem Offsets.first_average (h : Offsets μ R M) (hr : 0 < R) (ha : 0 ≤ A) :
    (∫ η, ∫ ξ, A/R + (‖ξ‖ + ‖η‖) ∂μ ∂μ) ≤
      (M*packetMass R)^2 * ((A+2)/R) := by
  haveI := h.finite
  have hi := h.integrable
  have he : (fun η : Velocity => ∫ ξ, A/R + (‖ξ‖ + ‖η‖) ∂μ) =
      fun η => μ.real univ*(A/R) + ((∫ ξ, ‖ξ‖ ∂μ) + μ.real univ*‖η‖) := by
    funext η
    rw [integral_add (integrable_const _) (hi.add'' (integrable_const _)),
      integral_add hi (integrable_const _),integral_const,integral_const,smul_eq_mul,smul_eq_mul]
  rw [he,integral_add (integrable_const _) ((integrable_const _).add'' (hi.const_mul _)),
    integral_add (integrable_const _) (hi.const_mul _),integral_const,integral_const,
    integral_const_mul,smul_eq_mul,smul_eq_mul]
  have hp := h.positive
  have hu := packetMass_pos R
  have h₁ := mul_le_mul h.mass (mul_le_mul_of_nonneg_right h.mass (by positivity : 0 ≤ A/R))
    (by positivity) (by positivity)
  have h₂ := mul_le_mul h.mass h.moment (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)
  refine (add_le_add h₁ (add_le_add h₂ h₂)).trans_eq ?_
  ring

end Packets

end FengWangKac.Boltzmann
