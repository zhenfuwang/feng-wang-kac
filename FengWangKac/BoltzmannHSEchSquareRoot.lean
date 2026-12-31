import FengWangKac.BoltzmannHSEchRemote

/-! # Uniform absolute fixed-angle convergence at order one half -/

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

namespace Raw
variable {J : Spin} {F₁ : Spin → ℝ}
theorem harvest_estimate (hg : Patch g X M) (v : Velocity) (hs : FoldAngle s) :
    Expected (spinLaw 0) (harvest g v s) (18*M) := by
  have hd := sin_pos hs
  have h₁ := (jolt_value hs hg.square (hg.measurable.pow_const 2) v).scale
    (pow_nonneg hd.le 3)
  have hM := hg.pos
  have h₂ := mate_value hs hg.square (hg.measurable.pow_const 2) (by positivity) v
  exact (h₁.add h₂).trans (le_of_eq (by field_simp; ring))

def fee (γ M : ℝ) :=
  2*M^2*(∫ z, localPower γ z) + (18*M+M*8) + 2*M*(8*M)*2

theorem inner_estimate (hγ : VerySoft γ) :
    Expected (spinLaw 0) (inner γ) (∫ z, localPower γ z) := by
  have hm := hγ.localPower_integrable
  have he := volume_spoke 0
  exact ⟨he.integrable_comp_of_integrable hm,
    (integral_preserving he hm.aestronglyMeasurable).le⟩

theorem absolute (hg : Patch g X M) (hx : ‖v‖ ≤ X)
    (hγ : VerySoft γ) (hs : FoldAngle s) :
    Expected (spinLaw 0) (fun J => |exchange γ g v s J|) (fee γ M*√s) := by
  have hm := hg.pos
  have h₁ := (inner_estimate hγ).scale (show 0 ≤ 2*M^2*√s by positivity)
  have hf : Expected volume g 1 := ⟨hg.integrable,hg.mass.le⟩
  have h₂ := ((harvest_estimate hg v hs).add
    ((mate_value hs hf hg.measurable zero_le_one v).scale hm.le)).scale (sqrt_nonneg s)
  have h₃ := (hg.turn v s hs).scale (show 0 ≤ 2*M by positivity)
  have h : s ≤ 2*√s := by
    have hs' : √s ≤ 2 := (Real.sqrt_le_left zero_le_two).mpr
      (by linarith [hs.2,Real.pi_le_four])
    nlinarith [Real.sq_sqrt hs.1.le,sqrt_nonneg s]
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*M*(8*M) by positivity)
  have he' : 2*M*(M*s) ≤ 2*M*(8*M)*2*√s := by
    nlinarith only [he,mul_nonneg (sq_nonneg M) hs.1.le]
  refine ((h₁.add (h₂.add h₃)).trans (show _ ≤ fee γ M*√s by unfold fee; linarith only [he'])).mono_ae
    ((exchange_meas hg.measurable v γ).comp measurable_prodMk_left).abs
    (ae_of_all _ fun _ => abs_nonneg _) ?_
  filter_upwards [spinLaw_pos 0] with J hJ
  rcases lt_or_ge J.1 1 with hr|hr
  · refine (inner_bound hg hx hJ hr hs γ).trans (le_add_of_nonneg_right ?_)
    have := turn_nonneg g v s J
    have := harvest_nn hs g v J
    have := hg.nonneg (mate v s J)
    positivity
  refine le_trans ((exchange_le hg hx hJ γ s).trans ?_) (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (inner_nn γ J)))
  rw [mul_add]
  refine add_le_add (high_jolt hg hx hγ hr hs) ?_
  have hw := (far_weight hγ hr).2.2
  rw [turn,abs_of_pos hJ,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (le_trans (le_of_eq (by ring : _ = J.1^γ*(1+J.1) *
    (M * |g (mate v s J)-g (partner v J)|))) (mul_le_mul_of_nonneg_right hw (by positivity))).trans
      (le_of_eq (by ring))

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
