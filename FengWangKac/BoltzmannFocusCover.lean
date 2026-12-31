import FengWangKac.BoltzmannFocusShift

/-! # Local and remote mass bounds with a common observation radius -/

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

open CapMass

structure Watch (f : Velocity → ℝ) (x : Velocity) (r R Q E U : ℝ) : Prop where
  local_cap : ∀ z, ‖z-x‖ ≤ 4*Q*r → sample (CapMass.cap (R*r)) f z ≤ E
  remote_cap : ∀ z, sample (CapMass.cap (R*r)) f z ≤ U

theorem Watch.small (hw : Watch f x r R Q E U) (hf : Density f) (hr : 0 < r)
    (hR : 1 ≤ R) (hq : 0 < Q) : sample (CapMass.cap r) f x ≤ E :=
  (sample_mono hf hr (le_mul_of_one_le_left hr.le hR) x).trans
    (hw.local_cap x (by rw [sub_self,norm_zero]; positivity))

theorem Watch.pay (hw : Watch f x r R Q E U) (hf : Density f) (hr : 0 < r)
    (hR : 1 ≤ R) (hJ : 1 ≤ J) (hQ : J ≤ Q) (hz : ‖z-x‖ ≤ 2*Q*r) :
    (∫ v in closedBall z (J*r), f v) ≤ 128*J^3*E := by
  rw [← one_mul (∫ v in closedBall z (J*r), f v)]
  refine cover hf hr hJ zero_le_one fun w hw' => ?_
  rw [one_mul]
  rw [mem_closedBall,dist_eq_norm] at hw'
  have hh : ‖w-x‖ ≤ 4*Q*r := by
    linarith [norm_sub_le_norm_sub_add_norm_sub w z x,mul_le_mul_of_nonneg_right hQ hr.le]
  exact (integral_mono ((probe_cone hr).int hf w) ((probe_cap hr).int hf w)
    (fun v => mul_le_mul_of_nonneg_right (cone_le_cap hr _) (hf.nonneg v))).trans
      ((sample_mono hf hr (le_mul_of_one_le_left hr.le hR) w).trans (hw.local_cap w hh))

theorem Watch.allowance (hw : Watch f x r R Q E U) (hf : Density f) (hr : 0 < r)
    (hR : 1 ≤ R) (hA : 2 ≤ A) (hQ : 8*A ≤ Q)
    (hx : Peak n (Q*r) r y f x) (hs : Slope n C) :
    Allowance (CapMass.cap r) f x r A Q (C*E) E U := by
  have hq : 0 < Q := by linarith
  have h := hw.small hf hr hR hq
  have hE := (CapMass.cap_nonneg hf _ _).trans h
  have hC := zero_lt_one.trans_le hs.size
  refine ⟨by linarith,by positivity,hE,(CapMass.cap_nonneg hf _ _).trans (hw.remote_cap x),
    hx.shift hf hr hq hs h,?_,fun z hz => ?_,fun z => ?_⟩
  · exact hw.pay hf hr hR (by linarith) hQ (by rw [sub_self,norm_zero]; positivity)
  · exact hw.pay hf hr hR (by norm_num) (by linarith) hz
  rw [← one_mul (∫ v in closedBall z (16*r), f v)]
  refine cover hf hr (by norm_num : (1:ℝ) ≤ 16) zero_le_one fun w _ => ?_
  rw [one_mul]
  exact (integral_mono ((probe_cone hr).int hf w) ((probe_cap hr).int hf w)
    (fun v => mul_le_mul_of_nonneg_right (cone_le_cap hr _) (hf.nonneg v))).trans
      ((sample_mono hf hr (le_mul_of_one_le_left hr.le hR) w).trans (hw.remote_cap w))

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
