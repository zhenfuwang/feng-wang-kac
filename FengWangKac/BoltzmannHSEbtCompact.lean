import FengWangKac.BoltzmannHSEbtLocal

/-! # Pointwise bound on the compact part of the translated pair test -/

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
def compactCharge (b : Angular) (L A r γ ν₀ M δ : ℝ) (f : Velocity → ℝ)
    (x h w v : Velocity) :=
  (r^ν₀ * (64*‖x-w‖^γ)) *
    ((M*f w) * channel r x w
      (changeMask b L A r ‖x-w‖ ‖x-(w+h)‖ (incoming (x,w))) v +
      M * (r^δ*f w + increment f h w) * channel r x w
        (opened b L A r ‖x-(w+h)‖ (incoming (x,w))) v)

theorem compactCharge_nn (hf : Stock f ν₀ X B P M δ) (hr : 0 < r)
    (b : Angular) (L A γ : ℝ) (x h w v : Velocity) :
    0 ≤ compactCharge b L A r γ ν₀ M δ f x h w v := by
  have hM := hf.nn
  have hw := hf.basic.nonneg w
  have ht := increment_nn f h w
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by positivity) (channel_nn (fun _ => abs_nonneg _) _ _ _ _))
      (mul_nonneg (by positivity) (channel_nn (opened_nn _ _ _ _ _ _) _ _ _ _)))

theorem residual_split (hf : Density f)
    (b : Angular) (L A r γ : ℝ) (x h v w : Velocity) :
    |residual b L A r γ f x h (v,w)| ≤
      f v*f w * |pulse b L A r ‖x-w‖ γ (cone r) x v w -
        pulse b L A r ‖x-(w+h)‖ γ (cone r) x v w| +
      together f h v w * |pulse b L A r ‖x-(w+h)‖ γ (cone r) x v w| := by
  refine (abs_sub_le _ (f v*f w * pulse b L A r ‖x-(w+h)‖ γ (cone r) x v w) _).trans ?_
  simp only [← mul_sub,← sub_mul,abs_mul,abs_of_nonneg (hf.nonneg _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (together_bound hf _ _ _) (abs_nonneg _))

theorem compact_residual (hf : Stock f ν₀ X B P M δ)
    (hs : Switch K A L r ‖x-w‖ ‖x-(w+h)‖)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hx : ‖x‖ ≤ X) (hv : ‖v-x‖ ≤ 1) (hv' : Good f X M δ r h v)
    (hγ : γ ∈ Icc (-3:ℝ) 0) :
    r^ν₀ * |residual b L A r γ f x h (v,w)| ≤
      compactCharge b L A r γ ν₀ M δ f x h w v := by
  have hr := hs.positive
  have hM := hf.nn
  have hw := hf.basic.nonneg w
  have ht := increment_nn f h w
  have he := (hv' (by linarith [norm_sub_norm_le v x])).1
  have hc := pulse_change hg (probe_cone hr) hs.room hγ
    (hs.delta_expected hb hg _).integrable v
  have hu := pulse_bound hg (probe_cone hr) hs.room hγ
    (opened_expected hg hs.threshold_pos (hs.threshold_low.trans hs.other.1) L _).integrable v
  refine (mul_le_mul_of_nonneg_left ((residual_split hf.basic b L A r γ x h v w).trans
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right he hw) hc
      (abs_nonneg _) (by positivity)) (mul_le_mul (together_local hf.basic hv' hx hv)
      hu (abs_nonneg _) (by positivity)))) (by positivity : 0 ≤ r^ν₀)).trans_eq ?_
  unfold compactCharge
  ring

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
