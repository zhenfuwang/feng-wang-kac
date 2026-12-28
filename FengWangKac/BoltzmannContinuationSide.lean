import FengWangKac.BoltzmannContinuationPair

/-! # Uniform averaging of the singular speed factor from the cubic integral -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

theorem side_measurable (hm : Measurable f) (k : ℕ) (γ : ℝ) : Measurable (side k γ f) := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hs := continuous_speed.measurable
  unfold side Relaxation.weight
  fun_prop

theorem partner_bound (hf : PositiveDensity f) (γ : ℝ) (v w : Velocity) :
    speed (v,w)^(γ+2)*f w ≤ partnerCost γ f v w := by
  have he : speed (v,w)^(γ+2) ≤ bracket w^2 + (speed (v,w)^(γ+2))^2 := by
    linarith only [sq_nonneg (speed (v,w)^(γ+2)-1/2),
      one_le_pow₀ (n := 2) (bracket_ge_one w)]
  rw [partnerCost,Relaxation.weight,← add_mul]
  exact mul_le_mul_of_nonneg_right he (hf.pos w).le

theorem side_mean (hk₀ : 0 < k) (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) :
    Expected volume (side k γ f) ((moment 2 f + radialCost γ B) * moment k f) := by
  have hm := side_measurable hf.continuous.measurable k γ
  have hi (v : Velocity) : Expected volume (fun w => side k γ f (v,w))
      (Relaxation.weight k f v * (moment 2 f + radialCost γ B)) := by
    refine ((partner_mean hf hγ hB v).scale (weight_nonneg hf.density k v)).mono
      (hm.comp (measurable_const.prodMk measurable_id))
      (fun w => side_nonneg hf.density k γ (v,w)) (fun w => ?_)
    exact mul_le_mul_of_nonneg_left (partner_bound hf.density γ v w)
      (weight_nonneg hf.density k v)
  have hj := (weight_int hf hk₀).const_mul (moment 2 f + radialCost γ B)
  have he (v : Velocity) : (∫ w, side k γ f (v,w)) ≤
      (moment 2 f + radialCost γ B) * Relaxation.weight k f v := (hi v).le.trans_eq (mul_comm _ _)
  have hk : Integrable (fun v => ∫ w, side k γ f (v,w)) := by
    refine hj.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (integral_nonneg (fun w => side_nonneg hf.density k γ (v,w)))]
    exact he v
  have hh : Integrable (side k γ f) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun v => (hi v).integrable),?_⟩
    simp_rw [Real.norm_of_nonneg (side_nonneg hf.density k γ _)]
    exact hk
  refine ⟨hh,?_⟩
  exact (integral_prod _ hh).trans_le ((integral_mono hk hj he).trans_eq (integral_const_mul _ _))

end Continuation

end FengWangKac.Boltzmann
