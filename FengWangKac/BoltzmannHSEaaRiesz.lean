import FengWangKac.BoltzmannHSEaaRegularized
import FengWangKac.BoltzmannHSLmFatou

/-! # Endpoint Riesz potential estimates for the density and Fisher information -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

theorem remove_scale (hg : ∀ v, 0 ≤ g v) (hi : Integrable g) (hp : 0 < P)
    (hs : 0 < s) (h : ∀ n, total g x P (scale s n) ≤ K) :
    Expected volume (fun v => g v * ‖v-x‖^(-P)) K := by
  have hm (n : ℕ) : Expected volume (weighted g x (P/2) (scale s n)) K :=
    ⟨weighted_int hg hi (scale_pos hs n) (half_pos hp) x, h n⟩
  refine Continuation.Viscosity.expected_limit hm
    (fun n v => mul_nonneg (hg v) (Clipped.inverse_pos (scale_pos hs n) _ _).le) ?_
  have he : ∀ᵐ v : Velocity ∂volume, v ≠ x := by simp [ae_iff]
  have hz : Tendsto (scale s) atTop (𝓝 0) := by
    simpa only [scale,mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul s
  filter_upwards [he] with v hv
  have ht : 0 < ‖v-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hh : Tendsto (fun n => Clipped.radius (scale s n) (v-x)) atTop
      (𝓝 (‖v-x‖^2)) := by
    simpa only [Clipped.radius,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using
      (hz.pow 2).add_const (‖v-x‖^2)
  have hl := hh.rpow_const (p := -(P/2)) (Or.inl (by positivity))
  rw [← Real.rpow_natCast_mul ht.le,show ((2:ℕ):ℝ)*(-(P/2)) = -P by push_cast; ring] at hl
  exact hl.const_mul (g v)

/-- The local growth bound can be summed all the way to the Riesz endpoint.
The constants are independent of the slice's individual regularity parameters
and of the velocity exponent. -/
theorem riesz (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1) (K B : ℝ) :
    ∃ R > (0:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K →
      ∀ m ≥ (1:ℝ), ∀ x, ‖x‖ ≤ m →
        Expected volume (fun v => FisherAt f v * ‖v-x‖^(-ν₀))
          (R*m^22*(1+Center.diss b γ f)) ∧
        Expected volume (fun v => f v * ‖v-x‖^(-(2+ν₀)))
          (R*m^22*(1+Center.diss b γ f)) := by
  obtain ⟨R,hR,h⟩ := regularized hb hu K B
  refine ⟨R,hR,?_⟩
  intro γ c C a A L f hγ hf h₁ h₂ hi m hm x hx
  obtain ⟨s,hs,ht⟩ := h hγ hf h₁ h₂ hi m hm x hx
  exact ⟨remove_scale (fisherAt_pos hf.density) (fisherAt_int hf)
    hb.exponent.1 hs (fun n => (ht n).1),
    remove_scale (fun v => (hf.density.pos v).le) hf.density.integrable
      (by linarith [hb.exponent.1]) hs (fun n => (ht n).2)⟩

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
