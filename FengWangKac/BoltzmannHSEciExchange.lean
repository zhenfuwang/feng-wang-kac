import FengWangKac.BoltzmannHSEciPair

/-! # Translation cost for the full fixed-angle bilinear increment -/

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
theorem short_move (hg : Patch g X M) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X)
    (hs : FoldAngle s) (hJ : 0 < J.1) (hr : J.1 < 1) :
    |Decay.spinChange g x s J - Decay.spinChange g y s J| ≤ 4*M^2*√‖x-y‖ := by
  have hk : ‖Boltzmann.kick s J‖ ≤ 1 :=
    (hs.kick_le _).trans ((mul_le_of_le_one_left (abs_nonneg _) (sin_le_one _)).trans
      (by rw [abs_of_pos hJ]; exact hr.le))
  have h₁ := mate_dist 0 s J
  rw [sub_zero,abs_of_pos hJ] at h₁
  have h₂ := partner_dist 0 J
  rw [sub_zero,abs_of_pos hJ] at h₂
  have he := near_move hg hx hy hk (h₁.trans hr.le)
  have he' := near_move hg hx hy (by simp : ‖(0:Velocity)‖ ≤ 1) (h₂.trans_le hr.le)
  have hu (v : Velocity) : v+partner 0 J = partner v J := by unfold partner; abel
  have hu' (v : Velocity) : v+mate 0 s J = mate v s J := by unfold mate; rw [← add_sub_assoc,hu]
  rw [hu',hu'] at he
  rw [add_zero,add_zero,hu,hu] at he'
  have hh : Decay.spinChange g x s J - Decay.spinChange g y s J =
      (g (x+Boltzmann.kick s J)*g (mate x s J) - g (y+Boltzmann.kick s J)*g (mate y s J)) -
      (g x*g (partner x J) - g y*g (partner y J)) := by
    unfold Decay.spinChange mate
    ring
  rw [hh]
  exact (abs_sub _ _).trans ((add_le_add he he').trans (le_of_eq (by ring)))

theorem exchange_move (hg : Patch g X M) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X)
    (hγ : VerySoft γ) (hd : ‖x-y‖ ≤ 1) (hs : FoldAngle s) (hJ : 0 < J.1) :
    √‖x-y‖ * |exchange γ g x s J - exchange γ g y s J| ≤
      (4*M^2*‖x-y‖)*inner γ J + payment g M x y s J := by
  have hp := Real.rpow_nonneg hJ.le γ
  rw [exchange,exchange,← mul_sub,abs_mul,abs_of_nonneg hp,mul_left_comm]
  rcases lt_or_ge J.1 1 with hr|hr
  · refine le_trans ?_ (le_add_of_nonneg_right (payment_nn hg _ _ _ _))
    rw [inner,localPower,spoke_norm,abs_of_pos hJ,indicator_of_mem (mem_Iio.mpr hr)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (short_move hg hx hy hs hJ hr) (sqrt_nonneg _)) hp).trans (le_of_eq ?_)
    rw [← Real.sq_sqrt (norm_nonneg (x-y))]
    simp only [Real.sqrt_sq (sqrt_nonneg _)]
    ring
  refine le_trans ?_ (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (inner_nn γ J)))
  exact (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
    hr (by linarith [hγ.2] : γ ≤ 0))).trans (remote_move hg hx hy hd s J)

def translatedFee (γ M K s : ℝ) :=
  4*M^2*(∫ z, localPower γ z) + (2*((sin (s/2)^3)⁻¹+8)+M)*(K+1+2*M)

theorem exchange_expected (hg : Patch g X M) (ht : Relaxation.TranslationBound g K)
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X)
    (hγ : VerySoft γ) (hd : ‖x-y‖ ≤ 1) (hs : FoldAngle s) :
    Expected (spinLaw 0) (fun J => √‖x-y‖ * |exchange γ g x s J - exchange γ g y s J|)
      (‖x-y‖ * translatedFee γ M K s) := by
  have hi := accent_price hg ht (x-y)
  have hm := accent_meas hg.toDensity (x-y)
  have h₁ := jolt_value hs hi hm x
  have h₂ := mate_value hs hi hm ((integral_nonneg (accent_nn hg.toDensity _)).trans hi.le) x
  have h₃ := partner_value hi hm x
  have he := ((inner_estimate hγ).scale (show 0 ≤ 4*M^2*‖x-y‖ by positivity)).add
    (((h₁.add h₂).scale zero_le_two).add (h₃.scale hg.pos.le))
  have hv (v : Velocity) : Measurable (exchange γ g v s) :=
    (exchange_meas hg.measurable v γ).comp measurable_prodMk_left
  refine (he.mono_ae (measurable_const.mul ((hv x).sub (hv y)).abs)
    (ae_of_all _ fun _ => by positivity) ((spinLaw_pos 0).mono fun _ hJ =>
      exchange_move hg hx hy hγ hd hs hJ)).trans (le_of_eq ?_)
  unfold translatedFee
  ring

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
