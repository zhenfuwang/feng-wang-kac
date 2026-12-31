import FengWangKac.BoltzmannHSEcgPatch

/-! # An angular square-root gain from a single local Hölder modulus -/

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
open Decay

def exchange (γ : ℝ) (g : Velocity → ℝ) (v : Velocity) (s : ℝ) (J : Spin) :=
  J.1^γ * spinChange g v s J

theorem exchange_meas (hg : Measurable g) (v : Velocity) (γ : ℝ) :
    Measurable (Function.uncurry (exchange γ g v)) := by
  have hp : Measurable (fun z : ℝ × Spin => partner v z.2) :=
    (continuous_partner continuous_const continuous_snd).measurable
  have hk : Measurable (fun z : ℝ × Spin => Boltzmann.kick z.1 z.2) :=
    (continuous_kick continuous_fst continuous_snd).measurable
  exact ((measurable_fst.comp measurable_snd).pow_const _).mul
    (((hg.comp (measurable_const.add hk)).mul (hg.comp (hp.sub hk))).sub
      (measurable_const.mul (hg.comp hp)))

theorem exchange_le (hg : Patch g X M) (hx : ‖v‖ ≤ X) (hJ : 0 < J.1) (γ s : ℝ) :
    |exchange γ g v s J| ≤ J.1^γ * (|g (jolt v s J)-g v| * g (mate v s J)
      + M * |g (mate v s J)-g (partner v J)|) := by
  rw [exchange,abs_mul,abs_of_nonneg (Real.rpow_nonneg hJ.le _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h : spinChange g v s J = (g (jolt v s J)-g v) * g (mate v s J) +
      g v * (g (mate v s J)-g (partner v J)) := by
    unfold spinChange jolt mate
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hg.nonneg _),abs_of_nonneg (hg.nonneg _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hg.bound hx (by simp)) (abs_nonneg _))

theorem partner_dist (v : Velocity) (J : Spin) : ‖partner v J - v‖ = |J.1| := by
  rw [partner,sub_right_comm,sub_self,zero_sub,norm_neg,spoke_norm]

theorem mate_dist (v : Velocity) (s : ℝ) (J : Spin) :
    ‖mate v s J-v‖ ≤ |J.1| := by
  rw [mate,partner_half,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,spoke_norm,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem short_kick (hs : FoldAngle s) (hJ : 0 < J.1) :
    ‖Boltzmann.kick s J‖ ≤ s*J.1 := by
  rw [kick_norm,abs_of_pos hJ,abs_of_pos (sin_pos hs)]
  exact mul_le_mul_of_nonneg_right
    ((Real.sin_le (by linarith [hs.1] : 0 ≤ s/2)).trans (by linarith [hs.1])) hJ.le

def inner (γ : ℝ) (J : Spin) := localPower γ (spoke J 0)

theorem inner_nn (γ : ℝ) (J : Spin) : 0 ≤ inner γ J := localPower_nonneg _ _

theorem inner_bound (hg : Patch g X M) (hx : ‖v‖ ≤ X) (hJ : 0 < J.1)
    (hr : J.1 < 1) (hs : FoldAngle s) (γ : ℝ) :
    |exchange γ g v s J| ≤ (2*M^2*√s) * inner γ J := by
  have hM := hg.pos
  have h₁ : ‖mate v s J-v‖ ≤ 1 :=
    (mate_dist _ _ _).trans (by rw [abs_of_pos hJ]; exact hr.le)
  have h₂ : ‖partner v J-v‖ ≤ 1 := by rw [partner_dist,abs_of_pos hJ]; exact hr.le
  have h₃ := hg.bound hx h₁
  have hk : ‖Boltzmann.kick s J‖ ≤ s :=
    (short_kick hs hJ).trans (mul_le_of_le_one_right hs.1.le hr.le)
  have hk' : ‖Boltzmann.kick s J‖ ≤ 1 :=
    (hs.kick_le _).trans ((mul_le_of_le_one_left (abs_nonneg _) (Real.sin_le_one _)).trans
      (by rw [abs_of_pos hJ]; exact hr.le))
  have ha : |g (jolt v s J)-g v| ≤ M*√s := by
    refine (hg.change hx ?_).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hM.le)
    · simpa only [jolt,add_sub_cancel_left]
    · simpa only [jolt,add_sub_cancel_left]
  have hb : |g (mate v s J)-g (partner v J)| ≤ M*√s := by
    rw [Real.sqrt_eq_rpow]
    refine (hg.control.2 _ (by linarith [norm_sub_norm_le (mate v s J) v])
      _ (by linarith [norm_sub_norm_le (partner v J) v])).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)) hM.le)
    rw [mate,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hk
  have he : inner γ J = J.1^γ := by
    rw [inner,localPower,spoke_norm,abs_of_pos hJ,indicator_of_mem (mem_Iio.mpr hr)]
  rw [he,mul_comm]
  refine (exchange_le hg hx hJ γ s).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (add_le_add (mul_le_mul ha h₃ (hg.nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hb hM.le)).trans (le_of_eq (by ring))

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
