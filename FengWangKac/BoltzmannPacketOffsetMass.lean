import FengWangKac.BoltzmannPacketOffsetDensity

/-! # Mass, first moment and tails of each offset law -/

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
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

theorem density_finite (hi : Integrable f) (hp : ∀ v, 0 ≤ f v) :
    IsFiniteMeasure (velocityLaw f) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  exact ENNReal.ofReal_ne_top

theorem density_real (hi : Integrable f) (hp : ∀ v, 0 ≤ f v) (hm : MeasurableSet H₁) :
    (velocityLaw f).real H₁ = ∫ v in H₁, f v := by
  rw [Measure.real,velocityLaw,withDensity_apply _ hm,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hi.integrableOn.aestronglyMeasurable]

theorem offset_finite (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    IsFiniteMeasure (offset B ε R) :=
  density_finite (offset_mass_expected hB hε hR).integrable (fun v => (offset_pos hε hR B v).le)

theorem offset_mass (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    (offset B ε R).real univ ≤ ε*radialMass 0*packetMass R := by
  have he := offset_mass_expected hB hε hR
  rw [offset,density_real he.integrable (fun v => (offset_pos hε hR B v).le) MeasurableSet.univ,
    setIntegral_univ,mul_right_comm ε]
  exact he.le

theorem offset_moment (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    ∫ v, ‖v‖ ∂offset B ε R ≤ ε*radialMass 1*packetMass R/R := by
  rw [offset,velocityLaw,integral_withDensity_eq_integral_toReal_smul₀
    (offset_meas B ε R).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (offset_pos hε hR B _).le,smul_eq_mul,
    mul_comm (offsetDensity B ε R _)]
  exact (offset_first_expected hB hε hR).le.trans_eq (by ring)

theorem offset_tail (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R)
    (hd : 0 ≤ D) (hm : MeasurableSet H₁) (hs : ∀ v ∈ H₁, D ≤ ‖v‖) :
    (offset B ε R).real H₁ ≤ ε*radialMass 0*packetMass R*exp (-B*D^2) := by
  have hi := (offset_mass_expected hB hε hR).integrable
  rw [offset,density_real hi (fun v => (offset_pos hε hR B v).le) hm]
  have hc := mul_pos (mul_pos hε (packetMass_pos R)) (exp_pos (-B*D^2))
  have he := (radial_expected hR 0).scale hc.le
  refine (setIntegral_mono_on hi.integrableOn he.integrable.integrableOn hm
    (fun v hv => offset_bound hB hε hR hd (hs v hv))).trans ?_
  refine (setIntegral_le_integral he.integrable (ae_of_all _ fun v => ?_)).trans
    (he.le.trans_eq (by ring))
  exact mul_nonneg hc.le (mul_nonneg (by positivity) (radialExp_nonneg _ _))

theorem offset_integrable (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    Integrable (fun v => ‖v‖) (offset B ε R) := by
  rw [offset,velocityLaw,integrable_withDensity_iff_integrable_smul₀'
    (offset_meas B ε R).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (offset_pos hε hR B _).le,smul_eq_mul,
    mul_comm (offsetDensity B ε R _)]
  exact (offset_first_expected hB hε hR).integrable

end Packets

end FengWangKac.Boltzmann
