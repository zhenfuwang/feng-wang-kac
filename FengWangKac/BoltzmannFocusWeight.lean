import FengWangKac.BoltzmannFocusPotential

/-! # A weighted critical inverse moment controls both scale tests -/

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

open LocalMass.Interior

theorem Inverse.light (h : Inverse f κ n B) (hf : Density f) (hk : 0 < κ)
    (hr : r ∈ Ioc (0:ℝ) 1) : Light f r κ (3^n * B) n := by
  intro x
  have h₁ := hr.1
  have hh := (h x).scale (by positivity : (0:ℝ) ≤ 3^n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh.le (Real.rpow_nonneg h₁.le κ))
  rw [sample,← integral_const_mul,← integral_mul_const]
  refine integral_mono_ae (((CapMass.probe_cap h₁).int hf x).const_mul _)
    (hh.integrable.mul_const _) ?_
  filter_upwards [off_center x] with v hv
  have hp := hf.nonneg v
  have hb := bracket_pos v
  rw [Interior.kernel,Relaxation.weight]
  rcases le_total r ‖v-x‖ with hd|hd
  · rw [CapMass.cap_zero h₁ hd,zero_mul,mul_zero]
    positivity
  have ht : ‖x‖ ≤ ‖v-x‖+‖v‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  have hd' : 0 < ‖v-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have ha : (1:ℝ) ≤ ‖v-x‖^(-κ) * r^κ := by
    rw [Real.rpow_neg hd'.le,← div_eq_inv_mul,one_le_div (Real.rpow_pos_of_pos hd' _)]
    exact Real.rpow_le_rpow hd'.le hd hk.le
  calc
    _ ≤ (3*bracket v)^n * f v := mul_le_mul
      (pow_le_pow_left₀ (by positivity)
        (by linarith [hr.2,norm_le_bracket v,bracket_ge_one v]) n)
      (mul_le_of_le_one_left hp (CapMass.cap_mem _ _).2)
      (mul_nonneg (CapMass.cap_mem _ _).1 hp) (by positivity)
    _ ≤ (3*bracket v)^n * f v * (‖v-x‖^(-κ)*r^κ) :=
      le_mul_of_one_le_right (by positivity) ha
    _ = _ := by rw [mul_pow]; ring

theorem Inverse.test (h : Inverse f κ n B) (hf : Density f) (hk : 0 < κ)
    (hB : 0 ≤ B) : Test f κ n := by
  refine ⟨3^n*B,by positivity,Eventually.frequently ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  exact ⟨fun x => (h.budget hf hk hr.1 x).trans (le_mul_of_one_le_left hB
    (one_le_pow₀ (by norm_num))),h.light hf hk hr⟩

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
