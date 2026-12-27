import FengWangKac.BoltzmannPacketReversal

/-! # Gain mass created by two incoming packets -/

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

theorem marked_gain_bound (hw : W.pair.Bounded L)
    (hu : ∀ p, ‖J p‖ ≤ 1) (p : Pair) : ‖Uniformization.gain W J p‖ ≤ L := by
  refine ((clock_of_bound hw).gain_bound hu p).trans ?_
  rw [mul_one]
  exact hw.bound p

theorem marked_gain_int (hw : W.pair.Bounded L) [IsFiniteMeasure π₀]
    (hm : Measurable J) (hu : ∀ p, ‖J p‖ ≤ 1) :
    Integrable (Uniformization.gain W J) π₀ :=
  Integrable.of_bound (gain_meas W hm).aestronglyMeasurable L
    (ae_of_all _ (marked_gain_bound hw hu))

theorem opposite_gain (hw : W.pair.Bounded L) (hf : PositiveDensity f)
    (hc : Creates W H₁ H₂ H₃ A₁ R a) (hs : A₁ ⊆ A₂)
    (hm : MeasurableSet A₂) (h₂ : MeasurableSet H₂) (h₃ : MeasurableSet H₃) :
    (velocityLaw f).real H₂ * (velocityLaw f).real H₃ * a ≤
      ∫ p in A₂, averagedGain W f p := by
  haveI := velocityLaw_prob hf
  let J' := A₂.indicator (fun _ => (1 : ℝ))
  have hj : Measurable J' := measurable_const.indicator hm
  have hn (p : Pair) : 0 ≤ J' p := indicator_nonneg (fun _ _ => zero_le_one) _
  have hu (p : Pair) : ‖J' p‖ ≤ 1 := by by_cases hp : p ∈ A₂ <;> simp [J',hp]
  have hi := marked_gain_int (π₀ := (velocityLaw f).prod (velocityLaw f)) hw hj hu
  rw [gain_mass hw hf hm,meanPair]
  refine le_trans ?_ (setIntegral_le_integral (s := H₂ ×ˢ H₃) hi (ae_of_all _ fun p =>
    integral_nonneg fun σ => mul_nonneg (W.nonneg _) (hn _)))
  have he : (∫ _ : Pair in H₂ ×ˢ H₃, a ∂(velocityLaw f).prod (velocityLaw f)) =
      (velocityLaw f).real H₂ * (velocityLaw f).real H₃ * a := by
    rw [setIntegral_const,smul_eq_mul,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  rw [← he]
  refine setIntegral_mono_on (integrable_const a).integrableOn hi.integrableOn
    (h₂.prod h₃) ?_
  intro p hp
  obtain ⟨S,hS,ha,hh⟩ := hc.hit p.1 hp.1 p.2 hp.2
  refine ha.trans (le_trans (le_of_eq ?_) (setIntegral_le_integral (s := S)
    ((clock_of_bound hw).gain_integrable hj hu p)
    (ae_of_all _ fun σ => mul_nonneg (W.nonneg _) (hn _))))
  refine setIntegral_congr_fun hS fun σ hσ => ?_
  have ho : outgoing p σ ∈ A₁ := by
    simpa using hh σ hσ 0 0 (by simp) (by simp)
  simp [hs ho]

theorem tube_inside (hr : 0 < R) : tube R 5 ⊆ tube R 6 := by
  rintro p ⟨s,hs,σ,hσ,hv,hw⟩
  have hl : (5:ℝ)/R < 6/R := div_lt_div_of_pos_right (by norm_num) hr
  exact ⟨s,hs,σ,hσ,hv.trans hl,hw.trans hl⟩

end Packets

end FengWangKac.Boltzmann
