import FengWangKac.BoltzmannHSEcdBlend

/-! # Comparison of neighboring scales for signed cone averages -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Signal
theorem blend_error (ho : Flat f (X+2) C R δ) (hf : Signal f)
    (hr : r ∈ Ioc 0 R) (hu : r ≤ 1) (hs : 0 < s) (he : s ≤ 2*r)
    (hx : ‖x‖ ≤ X) :
    |blend r s f x / (area r * area s) - mean r f x| ≤ 2*C*r^δ := by
  have hp := hr.1
  have hq := area_pos hs
  have hi : Integrable (fun y => cone s y * mean r f (x+y)) := by
    simp only [mean,← mul_div_assoc]
    exact (blend_int hf hp hs x).div_const _
  have hj := (cone_integrable hs).mul_const (mean r f x)
  have hh : blend r s f x / area r - area s * mean r f x =
      ∫ y, (cone s y * mean r f (x+y) - cone s y * mean r f x) := by
    rw [integral_sub hi hj,integral_mul_const]
    simp only [mean,← mul_div_assoc,integral_div,blend,area]
  have h₁ : |blend r s f x / area r - area s * mean r f x| ≤ area s * (2*C*r^δ) := by
    rw [hh,show area s * (2*C*r^δ) = ∫ y, cone s y * (2*C*r^δ) by rw [integral_mul_const,area]]
    refine abs_integral_le_integral_abs.trans
      (integral_mono (hi.sub hj).abs ((cone_integrable hs).mul_const _) fun y => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (cone_mem hs _).1]
    rcases le_total s ‖y‖ with hy|hy
    · rw [cone_zero hs hy,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (ho.twice hr hu hx (hy.trans he)) (cone_mem hs _).1
  rw [div_mul_eq_div_div,show blend r s f x / area r / area s - mean r f x =
    (blend r s f x / area r - area s * mean r f x) / area s by
    rw [sub_div,mul_div_cancel_left₀ _ hq.ne'],abs_div,abs_of_pos hq,
    div_le_iff₀ hq,mul_comm _ (area s)]
  exact h₁

theorem adjacent (ho : Flat f (X+2) C R δ) (hf : Signal f)
    (hc : 0 ≤ C) (hd : 0 ≤ δ) (hr : r ∈ Ioc 0 R) (hu : r ≤ 1)
    (hs : 0 < s) (hs' : s ≤ r) (he : r ≤ 2*s) (hx : ‖x‖ ≤ X) :
    |mean r f x - mean s f x| ≤ 4*C*r^δ := by
  have ha := blend_error ho hf hr hu hs (by linarith) hx
  have hb := blend_error ho hf ⟨hs,hs'.trans hr.2⟩ (hs'.trans hu) hr.1 he hx
  rw [blend_comm hf hs hr.1,mul_comm (area s)] at hb
  rw [abs_sub_comm] at ha
  have hu' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hs' hd)
    (show 0 ≤ 2*C by positivity)
  exact (abs_sub_le _ _ _).trans (le_trans (add_le_add ha (hb.trans hu')) (le_of_eq (by ring)))

end Signal
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
