import FengWangKac.BoltzmannPacketWeak

/-! # Uniform convolution bounds for laws with bounded densities -/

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

structure Capped (μ : Measure Velocity) (D : ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  nonneg : 0 ≤ D
  le : μ ≤ ENNReal.ofReal D • volume

theorem Capped.density (hμ : IsProbabilityMeasure (velocityLaw f)) (hD : 0 ≤ D)
    (hf : ∀ᵐ v, f v ≤ D) : Capped (velocityLaw f) D := by
  refine ⟨hμ,hD,?_⟩
  rw [← withDensity_const]
  apply Measure.le_iff.mpr
  intro S hS
  rw [velocityLaw,withDensity_apply _ hS,withDensity_apply _ hS]
  exact lintegral_mono_ae ((ae_restrict_of_ae hf).mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

def potentialCost (γ D : ℝ) := 1 + D * (∫ z, localPower γ z)

theorem potentialCost_pos (γ : ℝ) (hD : 0 ≤ D) : 0 < potentialCost γ D :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hD (integral_nonneg (localPower_nonneg γ)))

theorem radial_majorant (hγ : VerySoft γ) (p : Pair) :
    radialFactor γ (speed p) ≤ 1 + localPower γ (relative p) := by
  have hp := speed_nonneg p
  by_cases he : speed p < 1
  · rw [localPower,Set.indicator_of_mem (show ‖relative p‖ ∈ Iio (1:ℝ) from he)]
    exact le_add_of_nonneg_of_le zero_le_one (mul_le_of_le_one_right
      (Real.rpow_nonneg hp _) (pow_le_one₀ hp he.le))
  have h := le_of_not_gt he
  have hx : 0 < speed p := zero_lt_one.trans_le h
  rw [radialFactor,← Real.rpow_two,← Real.rpow_add hx]
  exact le_add_of_le_of_nonneg (rpow_le_one_of_one_le_of_nonpos h (by linarith only [hγ.2]))
    (localPower_nonneg _ _)

theorem Capped.majorant (hc : Capped μ D) (hγ : VerySoft γ) (v : Velocity) :
    Expected μ (fun w => 1 + localPower γ (v-w)) (potentialCost γ D) := by
  haveI := hc.probability
  have hi := (integrable_comp_sub_left _ v).mpr hγ.localPower_integrable
  have hd := hi.smul_measure (ENNReal.ofReal_ne_top (r := D))
  have hm := hd.mono_measure hc.le
  refine ⟨(integrable_const _).add'' hm,?_⟩
  rw [integral_add (integrable_const _) hm,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hh := integral_mono_measure hc.le (ae_of_all _ fun w => localPower_nonneg γ (v-w)) hd
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hc.nonneg,
    show (∫ w, localPower γ (v-w)) = ∫ w, localPower γ w by rw [integral_sub_left_eq_self]] at hh
  exact add_le_add le_rfl hh

end Packets

end FengWangKac.Boltzmann
