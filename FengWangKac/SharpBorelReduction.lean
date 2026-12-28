import FengWangKac.SharpBorelIdentity
import FengWangKac.SharpLocal

/-! # The static correlation estimate for likelihoods over a velocity law -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}
variable {f : Velocity → ℝ} {R : Configuration n → ℝ}

theorem velocity_bound (hp : 1 < p) (hm : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {f : Velocity → ℝ} (hf : PositiveDensity f)
      {R : Configuration n → ℝ}, Measurable R →
      let ρ := (hf.law : Measure Velocity)
      Symmetric ρ R → 0 ≤ᵐ[iid ρ n] R → (∫ V, R V ∂iid ρ n) = 1 →
      Integrable (fun V => R V ^ p) (iid ρ n) → (∫ V, R V ^ p ∂iid ρ n) ≤ M →
      ∀ k, 0 < k → ∀ hk : k ≤ n, ∀ h₁ : 1 ≤ n,
        0 ≤ entropy ρ hk R - k * entropy ρ h₁ R ∧
        entropy ρ hk R - k * entropy ρ h₁ R ≤ C * k * ((k:ℝ)-1) / (n:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := local_entropy hp hm
  refine ⟨C,hC,?_⟩
  intro n f hf R hr ρ hs hn ha hi hb k hk hkn h₁
  have he := lift_pair hf hr hn ha hp hi
  have ht := h _ _ hf (lift_exchangeable hf hs) he
  rw [lift_power hf,← reference_integrable hf,← reference_integral hf] at ht
  have hd := ht hi hb k hk hkn
  rw [lift_block hf hkn,lift_block hf h₁] at hd
  exact hd

end FengWangKac.Sharp.Borel
