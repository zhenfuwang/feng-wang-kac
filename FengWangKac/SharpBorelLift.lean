import FengWangKac.SharpBorelVelocity

/-! # Exchangeability and entropy of the lifted velocity density -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}
variable {f : Velocity → ℝ} {R : Configuration n → ℝ}

def Symmetric (μ : Measure E) (R : Block E n → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (fun x => R (x ∘ σ)) =ᵐ[iid μ n] R

theorem Symmetric.sampled [IsProbabilityMeasure μ] {R : Block G n → ℝ}
    (hs : Symmetric ν R) (hg : MeasurePreserving g μ ν) :
    Symmetric μ (R ∘ sample g n) := by
  intro σ
  exact (product_transport hg n).quasiMeasurePreserving.ae (hs σ)

theorem lift_exchangeable (hf : PositiveDensity f)
    (hx : Symmetric (hf.law : Measure Velocity) R) :
    ExchangeableDensity (liftDensity f R) := by
  intro σ
  filter_upwards [(volume_ac hf n).ae_le (hx σ)] with V hV
  change R (V ∘ σ) = R V at hV
  simp only [liftDensity,tensorDensity_permute,hV]

theorem lift_pair (hf : PositiveDensity f)
    (hr : Measurable R) (hn : 0 ≤ᵐ[iid (hf.law : Measure Velocity) n] R)
    (hm : (∫ V, R V ∂iid (hf.law : Measure Velocity) n) = 1)
    (hp : 1 < p) (hi : Integrable (fun V => R V ^ p) (iid (hf.law : Measure Velocity) n)) :
    EntropyPair (liftDensity f R) (tensorDensity f) := by
  refine ⟨?_,ae_of_all _ (tensorDensity_pos hf.pos), (reference_integral hf R).symm.trans hm,
    tensorDensity_mass_one hf.mass,?_⟩
  · filter_upwards [(volume_ac hf n).ae_le hn] with V hV
    exact mul_nonneg (tensorDensity_pos hf.pos V).le hV
  rw [lift_entropy hf,← reference_integrable hf]
  exact integrable_entropy hr hn hp hi

end FengWangKac.Sharp.Borel
