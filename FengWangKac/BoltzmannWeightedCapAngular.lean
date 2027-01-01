import FengWangKac.BoltzmannWeightedCapRestricted

/-! # Gain of a full polynomial weight in the angular estimate -/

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
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

/-- Inverse of the velocity weight up to a uniform dilation. -/
def discount (x : Velocity) := (2/bracket x)^(2*(j₀+1))

theorem discount_pos (x : Velocity) : 0 < discount j₀ x := by
  have := bracket_pos x
  unfold discount
  positivity

theorem discount_covers (hd : 0 < δ) (hR : (1+(S.2:ℝ))*δ ≤ 1)
    (hx : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ)) :
    1 ≤ discount j₀ v₀ * PowerWeight.weight j₀ (atDirection S d).1 := by
  have hp : 0 < (S.2:ℝ) := S.2.property
  have h := mem_closedBall.mp hx
  rw [dist_comm,dist_eq_norm] at h
  have hh : bracket v₀ ≤ 2*bracket (atDirection S d).1 := by
    linarith only [h,bracket_le_dist_add v₀ (atDirection S d).1,bracket_ge_one (atDirection S d).1,
      hR,mul_pos hp hd]
  rw [discount,PowerWeight.weight_bracket,← mul_pow]
  apply one_le_pow₀
  rw [div_mul_eq_mul_div]
  exact (one_le_div (bracket_pos _)).mpr hh

def AtScale (b : Angular) (δ ν₀ K : ℝ) : Prop :=
  ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L →
    ∀ ⦃s t : ℝ⦄, s ≤ δ → 0 < t → ∀ S : Shell, ∀ v₀ : Velocity, (1+(S.2:ℝ))*δ ≤ 1 →
    (∫⁻ e, ENNReal.ofReal (target f S v₀ s e) ∂surface) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (δ^ν₀) * Fisher.circle b (sectionAt (scaled j₀ (discount j₀ v₀) f) S) +
        ∫⁻ e, ENNReal.ofReal (rest f S v₀ s t δ e) ∂surface)

theorem angular (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ K > (0:ℝ), ∀ δ : ℝ, ∀ hd : δ ∈ Ioc (0:ℝ) (1/4),
      AtScale j₀ (windowLaw hb.folded hd.1) δ ν₀ K := by
  refine ⟨_,mul_pos (by norm_num : (0:ℝ) < 4)
    (mul_pos (by norm_num : (0:ℝ) < 8192) (angularConstant_pos (show 0 < l/6 by linarith [hb.lower_pos]) ν₀)),?_⟩
  intro δ hd c C a A L f hf s t hs ht S v₀ hR
  refine rescale (show 0 < l/6 by linarith [hb.lower_pos]) hd.1 ν₀ ((area_lower (target_meas hf S v₀ s) hd).trans
    ((integrate_caps j₀ hf hd ht hs S v₀ (discount_pos j₀ v₀).le
      (fun _ hx => discount_covers j₀ hd.1 hR hx)).trans ?_))
  exact mul_le_mul_left' (mul_le_mul_left' (add_le_add
    (mul_le_mul_left' (average_upper hb (scaled_meas j₀ hf _ S) hd) _)
    (area_upper (rest_meas hf S v₀ s t δ) hd)) _) _

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
