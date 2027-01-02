import FengWangKac.BoltzmannAdaptiveFocusGeometry
import FengWangKac.BoltzmannCriticalBandSpatial

/-! # Pressure comparison on the growing spatial window of a high maximum -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace AdaptiveFocus
open LocalMass.Interior CriticalBand CapMass

/-- At large Z the cost of changing centers on the enlarged window is
at most half the pressure lower bound. -/
theorem small_shift (hν : 0 < ν₀) (hR : 1 ≤ R) (B K κ : ℝ) :
    ∀ᶠ Z in atTop, B*CriticalBand.factor κ K (ν₀/6)*(R*Z^3)^(ν₀/6) ≤ Z^ν₀/2 := by
  have hR' := one_pos.trans_le hR
  filter_upwards [eventually_gt_atTop (0:ℝ),large_cost
    (show 0 < ν₀-3*(ν₀/6) by linarith) (by norm_num : 0 < (1:ℝ)/2)
    (B*CriticalBand.factor κ K (ν₀/6)*R^(ν₀/6))] with Z hz h
  rw [Real.mul_rpow hR'.le (by positivity),← Real.rpow_natCast_mul hz.le,← mul_assoc]
  push_cast
  rw [neg_sub,Real.rpow_sub hz,← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  linarith only [h]

theorem compare (hm : Mass f κ K) (hν : 0 < ν₀) (hk : 0 < κ) (hr : 0 < r)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hz : 1 ≤ Z) (hL : 0 < L)
    (ha : B*CriticalBand.factor κ K (ν₀/6)*(R*Z^3)^(ν₀/6) ≤ Z^ν₀/2)
    (hb : B*(1+2^κ*(V+CriticalBand.factor κ K (ν₀/6)*L^(ν₀/6))) ≤ Z^ν₀/2)
    (h₁ : 1 + pressure f r κ y ≤ B*Z^ν₀)
    (h₂ : Z^ν₀ ≤ B*(1 + pressure f r κ y))
    (hd : ‖x-y‖ ≤ R*Z^3*r) :
    pressure f r κ x ≤ (2^κ*B+1)*Z^ν₀ ∧ V ≤ pressure f (L*r) κ x := by
  have hp := one_pos.trans_le hz
  have hB' := one_pos.trans_le hB
  have hR' := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hz (n := 3))
  have hα : 0 < ν₀/6 := by positivity
  constructor
  · refine (hm.spatial hk hα hr hR' (show pressure f r κ y ≤ B*Z^ν₀ by linarith) hd).trans ?_
    have h₀ := CriticalBand.factor_pos hm.pos hα κ
    have ha' := (le_mul_of_one_le_left (mul_nonneg h₀.le
      (Real.rpow_nonneg (zero_le_one.trans hR') (ν₀/6))) hB)
    linarith only [ha,ha',Real.rpow_nonneg hp.le ν₀]
  have hc := hm.radius hk hα hr (mul_pos hL hr) x
  rw [mul_div_cancel_right₀ _ hr.ne'] at hc
  rw [norm_sub_rev] at hd
  have hv := hm.spatial hk hα hr hR' hc hd
  by_contra! h
  have h₃ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h (by positivity : 0 < (2:ℝ)^κ)) hB'
  linarith only [ha,hb,h₂,mul_le_mul_of_nonneg_left hv hB'.le,h₃]

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
