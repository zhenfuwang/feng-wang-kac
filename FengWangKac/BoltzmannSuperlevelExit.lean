import FengWangKac.BoltzmannSuperlevelKick
import FengWangKac.BoltzmannSuperlevelPayment

/-! # A lower bound for the fraction of the excess removed at a fixed angle -/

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

structure Control (f : Velocity → ℝ) (γ R K : ℝ) : Prop where
  density : Density f
  soft : VerySoft γ
  radius : 0 < R
  price : 0 ≤ K
  potential : ∀ v, Expected volume (fun w => ‖w-v‖^γ * f w) K
  moments : ∃ B₂ B₃, Expected volume (Relaxation.weight 2 f) B₂ ∧
    Expected volume (fun w => f w^3) B₃ ∧ 4*(B₂+B₃) ≤ R^2

def knocked (M : ℝ) (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  f (partner v x) * (1-gate M f (v+kick s x))

theorem knocked_nn (hf : Density f) (M : ℝ) (v : Velocity) (s : ℝ) (x : Spin) :
    0 ≤ knocked M f v s x :=
  mul_nonneg (hf.nonneg _) (sub_nonneg.mpr (gate_mem _ _ _).2)

theorem Control.integrable (h : Control f γ R K) (M : ℝ) (v : Velocity) (s : ℝ) :
    Integrable (knocked M f v s) (spinLaw γ) := by
  have hf := h.density.measurable
  have hp : Expected (powerLaw γ) (fun z => f (v-z)) K := by
    rw [powerLaw_expected]
    simpa only [sub_right_comm v _ v,sub_self,zero_sub,norm_neg] using
      expectedReflection (h.potential v) v
  have hi : Integrable (fun x => f (partner v x)) (spinLaw γ) :=
    (spinLaw_expected γ 0 (by fun_prop) hp).integrable
  have hm := (gate_meas hf M).comp ((continuous_const.add
    (continuous_kick continuous_const continuous_id)).measurable :
      Measurable (fun x : Spin => v + kick s x))
  unfold knocked
  simp_rw [mul_comm (f (partner v _))]
  refine hi.bdd_mul (measurable_const.sub hm).aestronglyMeasurable ⟨1,fun x => ?_⟩
  have h₁ := gate_mem M f (v+kick s x)
  exact (Real.norm_of_nonneg (sub_nonneg.mpr h₁.2)).trans_le (sub_le_self _ h₁.1)

def retention (R U : ℝ) := (1+R)^3 * U^3

theorem retention_pos (hR : 0 < R) (hU : 1 ≤ U) : 0 < retention R U := by
  have hu := zero_lt_one.trans_le hU
  unfold retention
  positivity

theorem Control.exit (h : Control f γ R K) (hM : 0 < M) (hs : FoldAngle s)
    (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*size M f ≤ r^3)
    (hU : 1 ≤ U) (hv : bracket v ≤ U) :
    1/2 ≤ retention R U * ∫ x, knocked M f v s x ∂spinLaw γ := by
  have hm := h.density.measurable
  have hf := h.density.nonneg
  have hR := h.radius
  have hc := retention_pos hR hU
  obtain ⟨B₂,B₃,h₂,h₃,h₄⟩ := h.moments
  have hw := partner_expected γ v (by unfold Relaxation.weight bracket; fun_prop) h₂
  have hb := partner_expected γ v (by fun_prop) h₃
  have hp := ((hw.add hb).scale (by positivity : 0 ≤ (1:ℝ)/R^2)).trans
    (show 1/R^2*(B₂+B₃) ≤ (1:ℝ)/4 by field_simp; linarith only [h₄])
  have hh := small_target h.density hM hs hR hr hu ht γ v
  have hi : Expected (spinLaw γ) (knocked M f v s) (∫ x, knocked M f v s x ∂spinLaw γ) :=
    ⟨h.integrable M v s,le_rfl⟩
  obtain ⟨hj,he⟩ := partner_volume γ v hm h.density.integrable
  rw [h.density.mass] at he
  have hy := ((hi.scale hc.le).add hp).add hh
  suffices (1:ℝ) ≤ retention R U * (∫ x, knocked M f v s x ∂spinLaw γ) + 1/4 + 1/4 by linarith
  refine he.symm.trans_le ((integral_mono hj hy.integrable ?_).trans hy.le)
  intro x
  refine clip_scalar (hf (partner v x)) (Spread.weight_nonneg γ x) hR hc.le
    (gate_mem M f (v+kick s x)) ?_
  intro hx
  refine (Damping.clip_weight h.soft hR v x hx).trans ?_
  unfold retention
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ha := Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v)
    (show -γ ≤ (3:ℝ) by linarith [h.soft.1])
  rw [show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num,Real.rpow_natCast] at ha
  exact ha.trans (pow_le_pow_left₀ (bracket_pos v).le hv 3)

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
