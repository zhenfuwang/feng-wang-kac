import FengWangKac.BoltzmannFreeConePartner

/-! # Coarse Morrey control suffices to sum over remote partners -/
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
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace FreeCone
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}

theorem remote_sum (hg : Charges b ν₀ G) (hu : ν₀ < 1) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hf : Density f) (hr : 0 < r) (hx : AtPeak f r x)
    (he : κ = -(γ+ν₀)) (hk : 0 < κ) (ha : 6*(α+α) = ν₀)
    (hL : L = 16^6) (hs : L*r ≤ 1) (hW : 1 ≤ W)
    (hP : CapMass.Growth f (2*r) (W*r^(-α)) (κ+α))
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * CapMass.drift b γ f x r (localPairs x L r)ᶜ ≤
      cost G * sample (CapMass.cap r) f x * (toll 1 (κ+α) α * W) := by
  have hL' : 2 ≤ L := by rw [hL]; norm_num
  have hl : 1 ≤ L := by linarith
  have hr' : r ≤ 1 := by nlinarith
  have hα : 0 < α := by linarith
  have hB : 1 ≤ W*r^(-α) :=
    one_le_mul_of_one_le_of_one_le hW (by
      rw [Real.rpow_neg hr.le]
      exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hr.le hr' hα.le))
  obtain ⟨h₁,h₂⟩ := FarDecay.sum hf hB (add_pos hk hα) hα hP hr (zero_lt_one.trans_le hl)
    (mul_le_mul_of_nonneg_right hL' hr.le) hs x
  have ht := toll_pos hB hα (κ+α)
  have h₃ := h₂.trans (mul_le_of_le_one_right ht.le
    (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hα.le)))
  have h₄ : r^α * toll (W*r^(-α)) (κ+α) α ≤ toll 1 (κ+α) α * W := by
    have h₅ : r^α * r^(-α) = 1 := by rw [← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero]
    unfold toll
    linarith only [(Real.rpow_le_one hr.le hr' hα.le).trans hW,
      congrArg (fun s => 128*W*Morrey.shells (κ+α) α * s) h₅]
  have hn := mul_nonneg (cost_pos (zero_lt_one.trans_le hg.size)).le (CapMass.cap_nonneg hf r x)
  rw [CapMass.far_eq hi]
  unfold CapMass.test at hi ⊢
  rw [Frozen.outer_eq hi,← integral_const_mul]
  refine (integral_mono_ae ((Frozen.outer_int hi).integrableOn.const_mul _)
    (h₁.const_mul (cost G * sample (CapMass.cap r) f x * r^(α+α))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hw
    rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hw
    exact remote hg hu hν hγ hf hr hx he hk ha (by rw [← hL]; exact hs)
      (by rw [← hL]; exact hw.le)
  rw [integral_const_mul,Real.rpow_add hr,mul_assoc _ (r^α*r^α),mul_assoc (r^α)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ r^α)).trans h₄) hn

end FreeCone
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
