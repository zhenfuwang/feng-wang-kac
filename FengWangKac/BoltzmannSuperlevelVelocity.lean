import FengWangKac.BoltzmannSuperlevelExit

/-! # Integrating the loss over all incident velocities with a moment error -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

def sample (M : ℝ) (f : Velocity → ℝ) (s : ℝ) (z : Spin × Velocity) :=
  leak M f (eventAt z.2 s z.1)

def dispersed (γ M : ℝ) (f : Velocity → ℝ) (s : ℝ) :=
  ∫ z, sample M f s z ∂(spinLaw γ).prod volume

theorem sample_eq (γ M : ℝ) (f : Velocity → ℝ) (v : Velocity) (s : ℝ) :
    (fun x => sample M f s (x,v)) =ᵐ[spinLaw γ]
      (fun x => excess M f v * knocked M f v s x) := by
  filter_upwards [spinLaw_pos γ] with x hx
  change excess M f v * f (draw v s x).1 * (1 -
    gate M f (outgoing (v,(draw v s x).1) (draw v s x).2).1) = _
  rw [draw_outgoing _ _ hx,draw_partner,mul_assoc]
  rfl

theorem dispersed_nn (hf : Density f) (γ M s : ℝ) : 0 ≤ dispersed γ M f s :=
  integral_nonneg fun _ => leak_nn hf M _

theorem Control.escape (h : Control f γ R K) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*size M f ≤ r^3)
    (hU : 1 ≤ U) (v : Velocity) (p : ℕ) :
    excess M f v ≤
      2 * retention R U * (∫ x, sample M f s (x,v) ∂spinLaw γ) +
        (U^p)⁻¹ * Relaxation.weight p f v := by
  have hw := pow_nonneg (bracket_pos v).le p
  have hy := h.density.nonneg v
  have hp := zero_lt_one.trans_le hU
  have ha := retention_pos h.radius hU
  rcases le_or_gt (bracket v) U with hv|hv
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (mul_nonneg hw hy))
    rw [integral_congr_ae (sample_eq γ M f v s),integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left (h.exit hM hs hr hu ht hU hv) (excess_nn M f v)]
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity)
    (integral_nonneg fun _ => leak_nn h.density M _)) ?_
  apply (show excess M f v ≤ f v from max_le (sub_le_self _ hM.le) hy).trans
  rw [Relaxation.weight,← mul_assoc]
  exact le_mul_of_one_le_left hy
    ((one_le_inv_mul₀ (by positivity : 0 < U^p)).mpr (pow_le_pow_left₀ hp.le hv.le p))

theorem Control.dispersion (h : Control f γ R K) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*size M f ≤ r^3)
    (hU : 1 ≤ U) (hw : Expected volume (Relaxation.weight p f) B)
    (hi : Integrable (sample M f s) ((spinLaw γ).prod volume)) :
    tail M f ≤ 2 * retention R U * dispersed γ M f s + (U^p)⁻¹*B := by
  have hp := zero_lt_one.trans_le hU
  have hx : Expected volume (fun v => ∫ x, sample M f s (x,v) ∂spinLaw γ)
      (dispersed γ M f s) :=
    ⟨hi.integral_prod_right,(integral_prod_symm _ hi).symm.le⟩
  have hy := retention_pos h.radius hU
  have hh := (hx.scale (by positivity : 0 ≤ 2*retention R U)).add
    (hw.scale (by positivity : 0 ≤ (U^p)⁻¹))
  exact (integral_mono (excess_int h.density hM.le) hh.integrable
    (fun v => h.escape hM hs hr hu ht hU v p)).trans hh.le

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
