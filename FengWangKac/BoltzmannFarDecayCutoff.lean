import FengWangKac.BoltzmannFarDecayGear

/-! # Matching the focusing width to the observation radius -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}

theorem Tuning.cutoff (hy : 64 ≤ Y) (hr : 0 < r) (ha : a ≤ 1)
    (h : Y^(6*w₀.p)*r ≤ a) :
    Y^w₀.b*r ≤ a ∧ ∃ Z₁, Y^w₀.p ≤ Z₁ ∧ Z₁^6*r = 1 ∧ Z₁^3*(Y^w₀.b*r) ≤ 1/5 := by
  have hY : 1 ≤ Y := by linarith
  have hY' := zero_lt_one.trans_le hY
  have hb := w₀.radius_pos
  have hp := w₀.far.trans w₀.split
  refine ⟨(mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY
    (by linarith : w₀.b ≤ 6*w₀.p)) hr.le).trans h,?_⟩
  obtain ⟨Z₁,hz,hz'⟩ := root_scale hr zero_lt_one
  have he : (Y^w₀.p)^6 = Y^(6*w₀.p) := by
    rw [← Real.rpow_mul_natCast hY'.le,mul_comm (6:ℝ)]
    push_cast
    rfl
  have ht := scale_le hr hz.le (J := Y^w₀.p) (by rw [he,hz']; exact h.trans ha)
  refine ⟨Z₁,ht,hz',?_⟩
  have h₁ := (Real.rpow_le_rpow_of_exponent_le hY hp.le).trans ht
  have h₂ : 5 ≤ Z₁ := by
    have hm := (Real.rpow_one Y).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hY hb.le)
    linarith
  have h₃ : 5*Y^w₀.b ≤ Z₁^3 := (mul_le_mul h₂ h₁ (by positivity) hz.le).trans
    (by rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by decide))
  rw [le_div_iff₀ (by norm_num),← hz']
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ Z₁^3*r)]

theorem Tuning.reserve (w₀ : Tuning κ ν₀) (hν : 0 < ν₀) (B : ℝ) :
    ∀ᶠ Y in atTop, ∀ ⦃Z₁ : ℝ⦄, Y^w₀.p ≤ Z₁ → remoteSize B (Y^w₀.b) κ ≤
      localSize w₀.n (Y^(-w₀.s)) (Y^w₀.b) κ * Z₁^ν₀ := by
  have hp := sub_pos.mpr w₀.remote
  filter_upwards [(tendsto_rpow_atTop hp).eventually (eventually_ge_atTop B),
    eventually_gt_atTop (0:ℝ)] with Y h hy
  intro Z₁ hz
  rw [Real.rpow_sub hy,Real.rpow_mul hy.le,div_eq_inv_mul,← Real.rpow_neg hy.le] at h
  have H := h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hz hν.le)
    (by positivity))
  have hm : (1:ℝ) ≤ 2*52^w₀.n := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hz' : 0 < Z₁ := lt_of_lt_of_le (by positivity) hz
  have h' := H.trans (le_mul_of_one_le_left (by positivity) hm)
  unfold remoteSize localSize
  linarith only [mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (Y^w₀.b)^κ)]

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
