import FengWangKac.BoltzmannHSEciContinuity

/-! # Agreement of the strong flux representative and the literal collision integral -/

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
theorem continuous_value (hf : Integrable f) (hc : ContinuousAt f x) :
    value f x = f x := by
  apply Tendsto.limUnder_eq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have ha := area_pos hr.1
  have hi := (cone_integrable hr.1).comp_sub_right x
  have hj := (probe_cone hr.1).int_of_integrable hf x
  have hz : area r = ∫ v, cone r (v-x) := (integral_sub_right_eq_self (cone r) x).symm
  refine lt_of_le_of_lt ?_ (show ε/2 < ε by linarith)
  rw [Real.dist_eq,mean,show sample (cone r) f x / area r - f x =
    (sample (cone r) f x - area r * f x) / area r by rw [sub_div,mul_div_cancel_left₀ _ ha.ne'],
    abs_div,abs_of_pos ha,div_le_iff₀ ha,mul_comm (ε/2),hz,sample,← integral_mul_const,
    ← integral_mul_const,← integral_sub hj (hi.mul_const _)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hj.sub (hi.mul_const _)).abs (hi.mul_const _) fun v => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (cone_mem hr.1 _).1]
  rcases lt_or_ge ‖v-x‖ r with hv|hv
  · have hh := he (show dist v x < δ by rw [dist_eq_norm]; exact hv.trans hr.2)
    rw [Real.dist_eq] at hh
    exact mul_le_mul_of_nonneg_left hh.le (cone_mem hr.1 _).1
  simp [cone_zero hr.1 hv]

theorem translated_version (hf : Density f) (ht : Relaxation.TranslationBound f K) :
    Relaxation.TranslationBound (version f) K := by
  intro z
  have he := version_ae hf
  have h₀ : velocityL1 f (version f) = 0 := by
    rw [velocityL1]
    exact integral_eq_zero_of_ae (he.mono fun _ h => by simp [h])
  simpa only [h₀,add_zero,zero_add] using translation_change hf (version_density hf) ht z

theorem agreement (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1/2)
    (hg : Controlled (value (u t)) (X+2+4) K (1/2)) (hK : 1 ≤ K)
    (hx : ‖x‖ < X) :
    let g := version (u t)
    Absolute b γ g x ∧ value (flux b γ (u t)) x = Boltzmann.Q (full b γ) g g x := by
  intro g
  obtain ⟨M,hm⟩ := patch hl ht hg hK
  have he : flux b γ (u t) =ᵐ[volume] Boltzmann.Q (full b γ) g g := by
    rw [Viscosity.flux_eq]
    exact Q_congr _ (version_ae (hl.density t ht)).symm
  have h₁ := translated_version (hl.density t ht) (translation_limit hl ht)
  have h₂ := continuous hm h₁ S.soft hb hu
  have h₃ := h₂.continuousAt (isOpen_ball.mem_nhds (show x ∈ ball (0:Velocity) X by
    rw [mem_ball,dist_zero_right]; exact hx))
  rw [congr_value he]
  exact ⟨(frame hm hx.le S.soft hb hu).1,
    continuous_value ((flux_signal hl ht).integrable.congr he) h₃⟩

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
