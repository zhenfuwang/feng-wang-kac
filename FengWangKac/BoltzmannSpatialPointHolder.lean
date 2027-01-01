import FengWangKac.BoltzmannSpatialPointFrame

/-! # Uniform Hölder continuity of the physical collision operator -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Comparison

def constantQ (b : Angular) (γ M p : ℝ) := 2*amount γ M*fractional b p

theorem constantQ_nn (hb : PowerAngles b β ν₀ (π/2) l D) (hm : 0 < M) (γ p : ℝ) :
    0 ≤ constantQ b γ M p := by
  have h : 0 ≤ fractional b p := integral_nonneg_of_ae ((angleMeasure_range hb.folded).mono
    fun _ hs => Real.rpow_nonneg hs.1.le _)
  exact mul_nonneg (mul_nonneg zero_le_two (amount_nn hm _)) h

theorem collision_holder (hf : Profile f M δ) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hp : p ∈ Ioo ν₀ δ) (hr : ‖v-w‖ ≤ 2) :
    |Boltzmann.Q (full b γ) f f v - Boltzmann.Q (full b γ) f f w| ≤
      constantQ b γ M p*‖v-w‖^(δ-p) := by
  by_cases hv : v = w
  · rw [hv,sub_self,abs_zero]
    exact mul_nonneg (constantQ_nn hb hf.pos _ _) (by positivity)
  have hu := hp.1.trans hp.2
  obtain ⟨_,hi,he⟩ := physical hf hγ hb hu v
  obtain ⟨_,hj,he'⟩ := physical hf hγ hb hu w
  rw [he,he',← integral_sub hi hj,constantQ,mul_right_comm (2*amount γ M),fractional,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hi.sub hj).abs ((hb.moment hp.1).const_mul _) ?_)
  filter_upwards [angleMeasure_range hb.folded] with s hs
  exact interpolate hf hγ ⟨hb.exponent.1.trans hp.1,hp.2⟩ ⟨norm_sub_pos_iff.mpr hv,hr⟩ hs

theorem collision_cont (hf : Profile f M δ) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < δ) :
    Continuous (Boltzmann.Q (full b γ) f f) := by
  obtain ⟨p,hp,hp'⟩ := exists_between hu
  rw [continuous_iff_continuousAt]
  intro v
  have he := (((show ContinuousAt id v from continuousAt_id).sub (continuousAt_const (y := v))).norm.rpow_const
    (Or.inr (sub_nonneg.mpr hp'.le))).tendsto.const_mul (constantQ b γ M p)
  simp only [id_eq,sub_self,norm_zero,Real.zero_rpow (sub_pos.mpr hp').ne',mul_zero] at he
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [closedBall_mem_nhds v (by norm_num : (0:ℝ) < 2)] with w hw
  rw [Real.dist_eq]
  exact collision_holder hf hγ hb ⟨hp,hp'⟩ (by rwa [← dist_eq_norm,← mem_closedBall])

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
