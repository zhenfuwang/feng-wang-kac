import FengWangKac.SharpBorelReduction
import FengWangKac.SharpBorelTransport
import FengWangKac.HighEnergy

/-! # Static control of correlations on every standard Borel space -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

universe u

/-- The constant depends only on the exponent and the bound for its moment.
The likelihood R need only be nonnegative almost everywhere. -/
theorem static_entropy (hp : 1 < p) (hm : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
      (μ : Measure E) [IsProbabilityMeasure μ] {n : ℕ} {R : Block E n → ℝ},
      Measurable R → Symmetric μ R → 0 ≤ᵐ[iid μ n] R → (∫ x, R x ∂iid μ n) = 1 →
      Integrable (fun x => R x ^ p) (iid μ n) → (∫ x, R x ^ p ∂iid μ n) ≤ M →
      ∀ k, 0 < k → ∀ hk : k ≤ n, ∀ h₁ : 1 ≤ n,
        0 ≤ entropy μ hk R - k * entropy μ h₁ R ∧
        entropy μ hk R - k * entropy μ h₁ R ≤ C * k * ((k:ℝ)-1) / (n:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := velocity_bound hp hm
  have hf : PositiveDensity maxwellian := ⟨maxwellian_pos,integral_maxwellian⟩
  let ρ := (hf.law : Measure Velocity)
  letI : NoAtoms ρ := by
    change NoAtoms (volume.withDensity (fun v => ENNReal.ofReal (maxwellian v)))
    infer_instance
  refine ⟨C,hC,?_⟩
  intro E _ _ μ _ n R hr hs hn ha hi hb k hk hkn h₁
  obtain ⟨g,hg⟩ := Sampling.borel_transport ρ μ
  have he := product_transport hg n
  have hx : Measurable (fun x => R x ^ p) := hr.pow_const _
  have hd := h hf (hr.comp he.measurable) (hs.sampled hg) (he.quasiMeasurePreserving.ae hn)
    ((integral_transport he hr).trans ha) ((he.integrable_comp hx.aestronglyMeasurable).mpr hi)
    ((integral_transport he hx).trans_le hb) k hk hkn h₁
  rwa [entropy_transport hg hr hkn,entropy_transport hg hr h₁] at hd

end FengWangKac.Sharp.Borel
