import FengWangKac.BoltzmannPacketOffsets

/-! # Fubini on the two packet offsets and the independent axial center -/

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

def triple (μ : Measure Velocity) (R : ℝ) := (μ.prod (centers R)).prod μ

def sample (R : ℝ) : (Velocity × ℝ) × Velocity → Pair :=
  Prod.map (fun x => longPoint x.2 x.1) (shortPoint R)

theorem sample_meas (R : ℝ) : Measurable (sample R) := long_meas.prodMap (short_meas R)

theorem sample_law [IsFiniteMeasure μ] (R : ℝ) :
    (triple μ R).map (sample R) = (longLaw R μ).prod (shortLaw R μ) :=
  (Measure.map_prod_map _ _ long_meas (short_meas R)).symm

theorem Offsets.average (h : Offsets μ R M) (hr : 0 < R) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (z : Velocity) {G : (Velocity × ℝ) × Velocity → ℝ}
    (hi : Integrable G (triple μ R))
    (hb : ∀ ξ : Velocity, ‖ξ‖ ≤ R/500 → ∀ η : Velocity, ‖η‖ ≤ R/500 →
      ∀ s ∈ segment R, G ((ξ,s),η) ≤ B)
    (hl : ∀ ξ : Velocity, ‖ξ‖ ≤ R/500 → ∀ η : Velocity, ‖η‖ ≤ R/500 →
      ∀ s ∈ segment R, 0 < G ((ξ,s),η) → s ∈ reachInterval R A z ξ η) :
    (∫ p, G p ∂triple μ R) ≤ B * (400/R * ((M*packetMass R)^2 * ((A+2)/R))) := by
  haveI := h.finite
  have hx := h.integrable
  let H := fun p : Pair => A/R + (‖p.1‖ + ‖p.2‖)
  have hH : Integrable H (μ.prod μ) :=
    (integrable_const _).add'' ((hx.comp_fst μ).add'' (hx.comp_snd μ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.first_average hr ha) (by positivity : (0:ℝ) ≤ 400/R)) hB)
  rw [triple] at hi ⊢
  rw [integral_prod_symm _ hi,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_right
    ((hH.integral_prod_right.const_mul _).const_mul _)
  filter_upwards [hi.prod_left_ae,hH.prod_left_ae,h.small] with η hη hη' he
  rw [integral_prod _ hη]
  change _ ≤ B * (400/R * ∫ ξ, H (ξ,η) ∂μ)
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae hη.integral_prod_left ((hη'.const_mul _).const_mul _)
  filter_upwards [hη.prod_right_ae,h.small] with ξ hξ hd
  exact reach_average hr ha hB hξ z ξ η (hb ξ hd η he) (hl ξ hd η he)

theorem Offsets.opposite (h : Offsets μ R M) (hr : 0 < R) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (z : Velocity) (hm : Measurable G₁) (hi : Integrable G₁ ((longLaw R μ).prod (shortLaw R μ)))
    (hb : ∀ ξ : Velocity, ‖ξ‖ ≤ R/500 → ∀ η : Velocity, ‖η‖ ≤ R/500 →
      ∀ s ∈ segment R, G₁ (longPoint s ξ,shortPoint R η) ≤ B)
    (hl : ∀ ξ : Velocity, ‖ξ‖ ≤ R/500 → ∀ η : Velocity, ‖η‖ ≤ R/500 →
      ∀ s ∈ segment R, 0 < G₁ (longPoint s ξ,shortPoint R η) → s ∈ reachInterval R A z ξ η) :
    (∫ p, G₁ p ∂(longLaw R μ).prod (shortLaw R μ)) ≤
      B * (400/R * ((M*packetMass R)^2 * ((A+2)/R))) := by
  haveI := h.finite
  rw [← sample_law,integrable_map_measure hm.aestronglyMeasurable (sample_meas R).aemeasurable] at hi
  rw [← sample_law,integral_map (sample_meas R).aemeasurable hm.aestronglyMeasurable]
  exact h.average hr ha hB z hi hb hl

end Packets

end FengWangKac.Boltzmann
