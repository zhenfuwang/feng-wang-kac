import FengWangKac.BoltzmannHSUcResponse

/-! # Comparison of the two second-order terms at a positive maximum -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay
variable {G : ℝ}

theorem Move.principal (h : Move G y s X) (hgain : 1 ≤ G) (hf : Profile f M) (hw : 0 ≤ f w)
    (P Q : Velocity → ℝ) (hp : P v - Q v ≤ B) (hb : 0 ≤ B)
    (hm : ∀ z, P z - Q z ≤ P v - Q v) :
    response G y P v * f w - response G y Q v * f w ≤
      2*B*M*s * (size X * tail 8 w) := by
  have h₁ : response G y P v - response G y Q v ≤ (G-1)*(P v-Q v) := by
    unfold response
    linarith only [mul_le_mul_of_nonneg_left (hm (v+y)) h.factor.1]
  have hs := h.nonneg
  have hM := hf.nonneg
  have ht := tail_pos 8 w
  have hh : (G-1)*(P v-Q v) ≤ 2*s*B :=
    (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hgain)).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.defect) hb)
  rw [← sub_mul]
  refine (mul_le_mul (h₁.trans hh) ((le_abs_self _).trans (hf.value w)) hw (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (size_one X) (show 0 ≤ 2*B*M*s*tail 8 w by positivity)]

theorem Move.partner (h : Move G y s X) (hf : Profile f M) (hδ : 0 ≤ δ)
    (hx : ‖x‖ ≤ 2*δ) (hz : ‖z‖ ≤ 2*δ) (P Q : Velocity → ℝ)
    (hp : |P w| ≤ M*tail 8 w) (v : Velocity) :
    response G y f (v+x) * P w - response G y f (v+z) * Q w ≤
      12*M^2*min s δ*(size X * tail 8 w) + 4*M*s*(size X * |P w - Q w|) := by
  have hm := hf.nonneg
  have hs := h.nonneg
  have ht := size_pos X
  have h₁ := h.compare (x := x) (z := z) hf hf hδ (fun u => by
    have hv := hf.lip (u+z) (u+x)
    rw [add_sub_add_left_eq_sub] at hv
    exact hv.trans ((mul_le_mul_of_nonneg_left
      ((norm_sub_le x z).trans (add_le_add hx hz)) hm).trans_eq (by ring))) v
  have h₂ := h.bound hf (v+z)
  have hp' := mul_le_mul h₁ hp (abs_nonneg _) (by positivity)
  have hh := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (P w - Q w))
  rw [← abs_mul] at hp' hh
  linarith only [(le_abs_self _).trans hp',(le_abs_self _).trans hh]

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
