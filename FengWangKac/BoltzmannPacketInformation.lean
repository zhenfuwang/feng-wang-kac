import FengWangKac.BoltzmannPacketZoneGain

/-! # The extended gain coefficient and a local variational lower bound -/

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
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

/-- A positive numerator over vacuum has infinite cost. The cost of zero gain is zero. -/
def informationIntegrand (W : Rate) (f : Velocity → ℝ) (R : ℝ) (p : Pair) : ℝ≥0∞ :=
  if energy p ≤ R^2 then
    ENNReal.ofReal (averagedGain W f p ^ 2) /
      ENNReal.ofReal (gainMarginal W f p.1 * f p.2)
  else 0

def information (W : Rate) (f : Velocity → ℝ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, informationIntegrand W f R p

theorem quotient_dual {x y : ℝ} (hy : 0 ≤ y) (s : ℝ) :
    ENNReal.ofReal (2*s*x - s^2*y) ≤ ENNReal.ofReal (x^2) / ENNReal.ofReal y := by
  rcases hy.eq_or_lt with h|h
  · rw [← h,ENNReal.ofReal_zero]
    by_cases hx : x = 0
    · simp [hx]
    rw [ENNReal.div_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hx)).ne']
    exact le_top
  rw [← ENNReal.ofReal_div_of_pos h]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ h]
  nlinarith [sq_nonneg (x-s*y)]

theorem integral_le_extended {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {F : Ω → ℝ} {G : Ω → ℝ≥0∞} (hi : Integrable F ρ)
    (hle : ∀ᵐ x ∂ρ, ENNReal.ofReal (F x) ≤ G x) :
    ENNReal.ofReal (∫ x, F x ∂ρ) ≤ ∫⁻ x, G x ∂ρ := by
  have hp : Integrable (fun x => max (F x) 0) ρ := hi.pos_part
  refine (ENNReal.ofReal_le_ofReal (integral_mono hi hp (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ => le_max_right _ _)]
  exact lintegral_mono_ae (hle.mono fun x h => by simpa using h)

theorem information_dual (hw : W.pair.Bounded L) (hf : PlainDensity f)
    (hm : MeasurableSet A₁) (he : ∀ p ∈ A₁, energy p ≤ R^2) (s : ℝ) :
    ENNReal.ofReal (2*s*(∫ p in A₁, averagedGain W f p) -
      s^2 * ((velocityLaw (gainMarginal W f)).prod (velocityLaw f)).real A₁) ≤
        information W f R := by
  have hi : IntegrableOn (averagedGain W f) A₁ := (hf.gain_int hw).integrableOn
  have hj : IntegrableOn (product (gainMarginal W f) f) A₁ :=
    ((hf.marginal_int hw).mul_prod hf.integrable).integrableOn
  rw [law_pair_mass (hf.marginal_int hw) hf.integrable (hf.marginal_pos W) hf.nonneg hm,
    ← integral_const_mul,← integral_const_mul,
    ← integral_sub (hi.const_mul (2*s)) (hj.const_mul (s^2))]
  refine le_trans ?_ (setLIntegral_le_lintegral A₁ (informationIntegrand W f R))
  refine integral_le_extended ((hi.const_mul _).sub (hj.const_mul _)) ?_
  filter_upwards [ae_restrict_mem hm] with p hp
  rw [informationIntegrand,if_pos (he p hp)]
  exact quotient_dual (mul_nonneg (hf.marginal_pos W _) (hf.nonneg _)) _

end Packets

end FengWangKac.Boltzmann
