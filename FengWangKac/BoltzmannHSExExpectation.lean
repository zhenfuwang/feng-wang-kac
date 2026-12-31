import FengWangKac.BoltzmannHSExMean

/-! # Integrating the reflected majorant -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a a₀ A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

theorem cost_measurable (hm : Measurable f) (N : ℕ) (a γ : ℝ) :
    Measurable (cost N a γ f) := by
  have he : Measurable linearEnergy := by unfold linearEnergy; fun_prop
  have hw : Measurable (weighted N a f) :=
    ((poly_continuous N).measurable.comp (measurable_const.mul he)).mul hm
  have hc : Measurable (charged N a f) := he.mul hw
  have hs := continuous_speed.measurable
  unfold cost partner
  fun_prop

def pressure (N : ℕ) (a γ : ℝ) (f : Velocity → ℝ) (B : ℝ) :=
  2 * mean N a f + radialCost γ B

theorem cost_expectation (hf : LogSlice f c C a₀ A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) (N : ℕ) (ha : 0 ≤ a) :
    Expected volume (cost N a γ f) (pressure N a γ f B * reserve N a f) := by
  have hm := cost_measurable hf.continuous.measurable N a γ
  have hw : Expected volume (weighted N a f) (mean N a f) :=
    ⟨weighted_int hf N a,le_rfl⟩
  have hi (v : Velocity) : Expected volume (fun w => cost N a γ f (v,w))
      (charged N a f v * pressure N a γ f B) :=
    ((hw.scale zero_le_two).add (singular_mean hf.density hf.continuous.measurable hγ hB v)).scale
      (charged_pos hf.density ha N v).le
  have hj := (charged_int hf N a).const_mul (pressure N a γ f B)
  have he (v : Velocity) : (∫ w, cost N a γ f (v,w)) ≤
      pressure N a γ f B * charged N a f v := (hi v).le.trans_eq (mul_comm _ _)
  have hk : Integrable (fun v => ∫ w, cost N a γ f (v,w)) := by
    refine hj.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (integral_nonneg (fun w => cost_nonneg hf.density ha N γ (v,w)))]
    exact he v
  have hh : Integrable (cost N a γ f) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun v => (hi v).integrable),?_⟩
    simp_rw [Real.norm_of_nonneg (cost_nonneg hf.density ha N γ _)]
    exact hk
  refine ⟨hh,?_⟩
  exact (integral_prod _ hh).trans_le ((integral_mono hk hj he).trans_eq (integral_const_mul _ _))

theorem majorant_expectation (hf : LogSlice f c C a₀ A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) (b : Angular) (N : ℕ) (ha : 0 ≤ a) :
    Expected events (majorant N a γ f b)
      (4 * (a^2 * b.betaTwo * pressure N a γ f B * reserve N a f)) := by
  have hs := cost_expectation hf hγ hB N ha
  have hm := cost_measurable hf.continuous.measurable N a γ
  have hb : Measurable (both (cost N a γ f)) := hm.add (hm.comp measurable_swap)
  obtain ⟨hi,he⟩ := both_integral hs.integrable
  have h := angular_expectation hb
    ⟨hi,he.trans_le (mul_le_mul_of_nonneg_left hs.le zero_le_two)⟩ b
  exact (h.scale (by positivity : 0 ≤ 2*a^2)).trans (le_of_eq (by ring))

end FengWangKac.Boltzmann.Continuation.Exponential
