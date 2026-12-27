import FengWangKac.BoltzmannSchwartzWindow
import FengWangKac.BoltzmannUniformResponse
import FengWangKac.BoltzmannGainPenalty

/-! # Nonnegative densities for the gain estimates, allowing vacuum -/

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

structure PlainDensity (f : Velocity → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ f v
  integrable : Integrable f
  mass : (∫ v, f v) = 1

theorem plain (hf : PositiveDensity f) : PlainDensity f :=
  ⟨fun v => (hf.pos v).le,hf.integrable,hf.mass⟩

theorem PlainDensity.probability (h : PlainDensity f) : IsProbabilityMeasure (velocityLaw f) := by
  constructor
  rw [velocityLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg),h.mass,
    ENNReal.ofReal_one]

theorem law_mass (hi : Integrable f) (hp : ∀ v, 0 ≤ f v) (hm : MeasurableSet H₁) :
    (velocityLaw f).real H₁ = ∫ v in H₁, f v := by
  rw [Measure.real,velocityLaw,withDensity_apply _ hm,← ofReal_integral_eq_lintegral_ofReal
    hi.integrableOn (ae_of_all _ hp),ENNReal.toReal_ofReal (integral_nonneg hp)]

theorem law_pair_integral (hi : Integrable f) (hj : Integrable g)
    (hp : ∀ v, 0 ≤ f v) (hq : ∀ v, 0 ≤ g v) (J : Pair → ℝ) :
    (∫ p, J p ∂(velocityLaw f).prod (velocityLaw g)) = ∫ p, product f g p * J p := by
  have he : (velocityLaw f).prod (velocityLaw g) =
      volume.withDensity (fun p => ENNReal.ofReal (product f g p)) := by
    unfold velocityLaw
    rw [prod_withDensity₀ hi.aemeasurable.ennreal_ofReal hj.aemeasurable.ennreal_ofReal]
    congr 1
    funext p
    exact (ENNReal.ofReal_mul (hp p.1)).symm
  have ht : Integrable (product f g) := hi.mul_prod hj
  rw [he,integral_withDensity_eq_integral_toReal_smul₀ ht.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hn (p : Pair) : 0 ≤ product f g p := mul_nonneg (hp _) (hq _)
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem law_pair_mass (hi : Integrable f) (hj : Integrable g)
    (hp : ∀ v, 0 ≤ f v) (hq : ∀ v, 0 ≤ g v) (hm : MeasurableSet A₁) :
    ((velocityLaw f).prod (velocityLaw g)).real A₁ = ∫ p in A₁, product f g p := by
  have he := law_pair_integral hi hj hp hq (A₁.indicator (fun _ => 1))
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at he
  rw [he,← integral_indicator hm]
  simp only [← Set.indicator_mul_right,mul_one]

theorem PlainDensity.outgoing (h : PlainDensity f) (hw : W.pair.Bounded L) :
    Integrable (outgoingMass f) W.pair.law := by
  have he := hw.target (f := product f f) (h.integrable.mul_prod h.integrable)
  simp only [Rate.pair_target] at he
  exact he

theorem PlainDensity.gain_int (h : PlainDensity f) (hw : W.pair.Bounded L) :
    Integrable (averagedGain W f) :=
  (W.pair.law_integrable.mp (h.outgoing hw)).integral_prod_left

theorem PlainDensity.marginal_int (h : PlainDensity f) (hw : W.pair.Bounded L) :
    Integrable (gainMarginal W f) :=
  (show Integrable (averagedGain W f) (volume.prod volume) from h.gain_int hw).integral_prod_left

theorem PlainDensity.gain_pos (h : PlainDensity f) (W : Rate) (p : Pair) :
    0 ≤ averagedGain W f p :=
  integral_nonneg fun _ => mul_nonneg (W.nonneg _) (mul_nonneg (h.nonneg _) (h.nonneg _))

theorem PlainDensity.marginal_pos (h : PlainDensity f) (W : Rate) (v : Velocity) :
    0 ≤ gainMarginal W f v :=
  integral_nonneg fun _ => h.gain_pos W _

end Packets

end FengWangKac.Boltzmann
