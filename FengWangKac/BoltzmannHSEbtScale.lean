import FengWangKac.BoltzmannHSEbtBudget

/-! # Endpoint scaling of simultaneous translations against the free spatial volume -/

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
def rawPrice (ν₀ γ G D L A M δ r d F I : ℝ) :=
  (r^ν₀ * (64*d^γ)) *
    ((M*F) * (bulk*r^3 * ((8*D+(L+1)*G)*(r/d)*(threshold A r d)^(-ν₀))) +
      M * (r^δ*F + I) * (bulk*r^3 * (G*(threshold A r d)^(-ν₀))))

theorem raw_scale (hγ : γ = -2-2*ν₀) (hr : 0 < r) (hA : 1 ≤ A) (hd : 0 < d)
    (G D L M δ F I : ℝ) :
    rawPrice ν₀ γ G D L A M δ r d F I =
      coefficient ν₀ A M r *
        (deltaCost G D L * (r/d * (F*d^(-(2+ν₀)))) +
          G * (r^δ * (F*d^(-(2+ν₀))) + I*d^(-(2+ν₀)))) := by
  calc
    _ = (64*bulk*M*r^3) * (r^ν₀*d^γ*((A/2)*r/d)^(-ν₀)) *
        (deltaCost G D L * (r/d) * F + G * (r^δ*F + I)) := by
      unfold rawPrice threshold deltaCost
      ring
    _ = _ := by
      rw [wide_scale hγ hr (by positivity : 0 < A/2) hd,coefficient]
      ring

theorem raw_le (hf : Stock f ν₀ X B P M δ)
    (hs : Switch K A L r ‖x-w‖ ‖x-(w+h)‖)
    (hγ : γ = -2-2*ν₀) (hG : 1 ≤ G) (hD : 0 < D)
    (hk : 0 < κ₀) (hx : ‖x‖ ≤ X) (hw : Good f X M δ r h w)
    (hl : ‖w‖ ≤ X+2 → 8*κ₀ ≤ f w) (hξ : ξ ≤ 1) :
    rawPrice ν₀ γ G D L A M δ r ‖x-w‖ (f w) (increment f h w) ≤
      compactPrice ν₀ G D L A M δ ξ κ₀ r f x h w := by
  rw [raw_scale hγ hs.positive hs.mid hs.pos,compactPrice]
  have he : f w * ‖x-w‖^(-(2+ν₀)) = kernel f x (2+ν₀) w := by
    rw [kernel,norm_sub_rev x w]
  rw [he]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (kernel_width hf.basic hs.positive hs.sep.le hξ _)
      (deltaCost_nn hG hD hs.long)) ?_) (coefficient_nn hf.nn hs.positive hs.mid _)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (weighted_increment hf hw hx hs.positive hk hl)) (zero_le_one.trans hG)

theorem compactCharge_expected (hf : Stock f ν₀ X B P M δ)
    (hs : Switch K A L r ‖x-w‖ ‖x-(w+h)‖)
    (hγ : γ = -2-2*ν₀) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hk : 0 < κ₀) (hx : ‖x‖ ≤ X) (hw : Good f X M δ r h w)
    (hl : ‖w‖ ≤ X+2 → 8*κ₀ ≤ f w) (hξ : ξ ≤ 1) :
    Expected volume (compactCharge b L A r γ ν₀ M δ f x h w)
      (compactPrice ν₀ G D L A M δ ξ κ₀ r f x h w) := by
  have hr := hs.positive
  have hM := hf.nn
  have hv := hf.basic.nonneg w
  have hi := increment_nn f h w
  have h₁ := channel_expected hr (fun _ => abs_nonneg _) (changeMask_meas _ _ _ _ _ _ _)
    (hs.delta_expected hb hg (incoming (x,w))) x w
  have h₂ := channel_expected hr (opened_nn _ _ _ _ _ _) (opened_meas _ _ _ _ _ _)
    (opened_expected hg hs.threshold_pos (hs.threshold_low.trans hs.other.1)
      L (incoming (x,w))) x w
  exact (((h₁.scale (show 0 ≤ M*f w by positivity)).add
    (h₂.scale (show 0 ≤ M * (r^δ*f w + increment f h w) by positivity))).scale
      (show 0 ≤ r^ν₀ * (64*‖x-w‖^γ) by positivity)).trans
        (raw_le hf hs hγ hg.size hb.upper_pos hk hx hw hl hξ)

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
