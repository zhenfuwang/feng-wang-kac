import FengWangKac.BoltzmannSpatialMomentKernel

/-! # Absorbing the partner cost into time-weighted dissipation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SpatialMoment
open Relaxation Continuation.Uniform LocalMass.Interior


variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}


variable {p₀ p₁ : ℝ}

theorem bill_bound (hf : LogSlice f c C a A L) (hs : 0 ≤ s) (hα : α ∈ Ioo (-3:ℝ) (-2))
    (hB : CapMass.Growth f 0 B 2) (h₁ : 1 ≤ B) (n : ℕ) :
    Expected volume (Uniform.bill n s α f) ((moment 2 f + penalty α B) * Uniform.dissipation n s f) := by
  have hm := bill_meas hf.continuous.measurable n s α
  have hi (v : Velocity) : Expected volume (fun w => Uniform.bill n s α f (v,w))
      (Uniform.stored n s f v * (moment 2 f + penalty α B)) :=
    (partner_bound hf hα hB h₁ v).scale (stored_pos hf.density hs n v).le
  have hj := (stored_int hf hs n).const_mul (moment 2 f + penalty α B)
  have he (v : Velocity) : (∫ w, Uniform.bill n s α f (v,w)) ≤
      (moment 2 f + penalty α B) * Uniform.stored n s f v := (hi v).le.trans_eq (mul_comm _ _)
  have hk : Integrable (fun v => ∫ w, Uniform.bill n s α f (v,w)) := by
    refine hj.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (integral_nonneg fun w => bill_nonneg hf.density hs n α (v,w))]
    exact he v
  have hh : Integrable (Uniform.bill n s α f) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun v => (hi v).integrable, ?_⟩
    simp_rw [Real.norm_of_nonneg (bill_nonneg hf.density hs n α _)]
    exact hk
  exact ⟨hh,(integral_prod _ hh).trans_le ((integral_mono hk hj he).trans_eq
    (integral_const_mul _ _))⟩

theorem budget_bound (hf : LogSlice f c C a A L) (hs : 0 ≤ s) (hα : α ∈ Ioo (-3:ℝ) (-2))
    (hB : CapMass.Growth f 0 B 2) (h₁ : 1 ≤ B) (hM : moment 2 f ≤ M)
    (hη : 0 < η) (hK : 0 < K) (hsmall : 2 * η * (M + penalty α B) ≤ 1 / 200)
    (n : ℕ) :
    Expected volume (Uniform.budget n s α η K f)
      (Uniform.residual n K η / (1 + s) ^ 2 * M - Uniform.dissipation n s f / 200) := by
  have hd := Uniform.dissipation_nonneg hf.density hs n
  have hb := (bill_bound hf hs hα hB h₁ n).scale (show 0 ≤ 2 * η by positivity)
  have hp : Expected volume (product f (Relaxation.weight 2 f)) M := by
    refine ⟨hf.density.integrable.mul_prod (weight_int hf (by decide : 0 < 2)), ?_⟩
    change (∫ p : Pair, f p.1 * Relaxation.weight 2 f p.2 ∂(volume.prod volume)) ≤ _
    rw [integral_prod_mul, hf.density.mass, one_mul]
    exact hM
  have hq : Expected volume (fun p => (-1 / 100) * product (Uniform.stored n s f) f p)
      ((-1 / 100) * Uniform.dissipation n s f) := by
    refine ⟨((stored_int hf hs n).mul_prod hf.density.integrable).const_mul _, ?_⟩
    rw [integral_const_mul]
    change (-1 / 100) * (∫ p : Pair, Uniform.stored n s f p.1 * f p.2 ∂(volume.prod volume)) ≤ _
    rw [integral_prod_mul, hf.density.mass, mul_one]
    exact le_rfl
  have h := (hb.add (hp.scale
    (div_nonneg (residual_pos hK hη n).le (sq_nonneg (1 + s))))).add hq
  refine h.trans ?_
  have he := (mul_le_mul_of_nonneg_left (add_le_add_left hM (penalty α B))
    (mul_pos zero_lt_two hη).le)
  linarith only [mul_le_mul_of_nonneg_right he hd, mul_le_mul_of_nonneg_right hsmall hd]

theorem majorant_bound (hf : LogSlice f c C a A L) (hs : 0 ≤ s) (hα : α ∈ Ioo (-3:ℝ) (-2))
    (hB : CapMass.Growth f 0 B 2) (h₁ : 1 ≤ B) (hM : moment 2 f ≤ M)
    (hη : 0 < η) (hK : 0 < K) (hsmall : 2 * η * (M + penalty α B) ≤ 1 / 200)
    (n : ℕ) (b : Angular) :
    Expected events (Uniform.majorant n s α η K f b)
      (2 * (Uniform.residual n K η / (1 + s) ^ 2 * M - Uniform.dissipation n s f / 200) * b.betaTwo) := by
  have hm := budget_meas hf.continuous.measurable n s α η K
  have he := budget_bound hf hs hα hB h₁ hM hη hK hsmall n
  obtain ⟨hi,hj⟩ := both_integral he.integrable
  exact angular_expectation (hm.add (hm.comp measurable_swap))
    ⟨hi,hj.trans_le (mul_le_mul_of_nonneg_left he.le zero_le_two)⟩ b

end SpatialMoment
end FengWangKac.Boltzmann.Continuation.Viscosity
