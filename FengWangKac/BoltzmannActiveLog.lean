import FengWangKac.BoltzmannShellInput

/-! # Quadratic flux integrability from a bound only on active transitions -/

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

def ActiveLog (W : Rate) (f : Velocity → ℝ) :=
  ∃ D, ∀ p σ, W (p,σ) ≠ 0 → |logIncrement f p σ| ≤ D

theorem ActiveLog.square_finite (h : ActiveLog W f) (hf : PositiveDensity f)
    (hw : W.pair.Bounded K) (hi : i ≠ j) (hF : Integrable F) :
    Integrable ((W.particle hi).squareFlux F (tensorDensity f)) (W.particle hi).law := by
  let J := W.particle hi
  let G : Configuration n → ℝ := tensorDensity f
  have hg : Integrable G := tensorDensity_integrable hf.integrable
  have hm : AEStronglyMeasurable (fun z => log (G (J.target z) / G z.1) ^ 2) J.law :=
    (((J.target_meas hg.1).aemeasurable.div (J.source_meas hg.1).aemeasurable).log.pow_const
      (2 : ℕ)).aestronglyMeasurable
  have he : ∀ᵐ z ∂J.law, J.rate z ≠ 0 := by
    rw [Jump.law,ae_withDensity_iff J.measurable.ennreal_ofReal]
    filter_upwards with z hz h₀
    exact hz (by rw [h₀,ENNReal.ofReal_zero])
  obtain ⟨D,hD⟩ := h
  have ht := (Rate.bounded_particle hi hw).source hF
  refine (ht.norm.mul_const (D^2)).mono' (ht.aestronglyMeasurable.mul hm) ?_
  filter_upwards [he] with z hz
  rw [Jump.squareFlux,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_pow,Rate.particle_target,tensor_ratio hf hi]
  exact pow_le_pow_left₀ (abs_nonneg _) (hD (extract i j z.1) z.2 hz) 2

theorem ActiveLog.square_integrable (h : ActiveLog W f) (hf : PositiveDensity f)
    (hw : W.pair.Bounded K) (hi : i ≠ j) (hF : Integrable F) :
    Integrable (fun V => F V * squareGainLog W f (extract i j V)) := by
  have he := ((W.particle hi).law_integrable.mp (h.square_finite hf hw hi hF)).integral_prod_left
  simp_rw [squareGainLog_integral hf W F hi] at he
  exact he

theorem ShellInput.active (h : ShellInput W b f a m L) : ActiveLog W f := h.cap

theorem ShellInput.square_near (h : ShellInput W b f a m L) (hW : BelowSpeed W ρ)
    (hr : ρ ≤ 1) (p : Pair) :
    squareGainLog W f p ≤ gainConstant m L b.betaTwo * ρ * closePair ρ p := by
  rcases le_or_gt (speed p) ρ with hp|hp
  · rw [closePair,if_pos hp,mul_one]
    have he := radialFactor_times_speed (γ := -3) le_rfl (speed_nonneg p) (hp.trans hr)
    have hh := (mul_le_mul_of_nonneg_right he (speed_nonneg p)).trans
      ((one_mul _).trans_le hp)
    refine (le_abs_self _).trans ((h.square W (fun _ => le_rfl) p (hp.trans hr)).trans ?_)
    rw [gainConstant,mul_right_comm _ b.betaTwo ρ]
    apply mul_le_mul_of_nonneg_right _ b.second_pos.le
    rw [sq (speed p),← mul_assoc _ (speed p),mul_assoc _ (radialFactor _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have he (σ : Direction) : W (p,σ) = 0 := hW _ hp
  simp [squareGainLog,he,closePair,not_le.mpr hp]

end FengWangKac.Boltzmann
