import FengWangKac.BoltzmannHSEoLoss

/-! # Supercritical parameters with residual angular smoothing -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

/-- σ measures the distance past the Fisher critical line. The exponent
k is the power in the spatial scale M⁻ᵏ for a maximum of height M. -/
structure Balance (γ₀ ν σ k : ℝ) : Prop where
  soft : VerySoft γ₀
  sum : γ₀ + (2+ν) = -σ
  gap : σ < ν
  positive : 0 < σ
  scale : (1-σ)*k = 1

namespace Balance

theorem make (hγ₀ : VerySoft γ₀) (h : γ₀+ν₀ < -2) (he : -2 < γ₀+2*ν₀) :
    ∃ σ k, Balance γ₀ ν₀ σ k := by
  let σ := -(γ₀+(2+ν₀))
  have ht : 0 < 1-σ := by unfold σ; linarith [hγ₀.1]
  exact ⟨σ,(1-σ)⁻¹,hγ₀,by unfold σ; ring,by unfold σ; linarith,
    by unfold σ; linarith,mul_inv_cancel₀ ht.ne'⟩

variable (H : Balance γ₀ ν₀ σ k)
include H

theorem angle : ν₀ ∈ Ioo (0:ℝ) 1 :=
  ⟨H.positive.trans H.gap,by linarith [H.sum,H.positive,H.soft.1]⟩

theorem exponent : 0 < k := by
  have hh : 0 < 1-σ := by linarith [H.angle.2,H.gap]
  exact pos_of_mul_pos_right (by rw [H.scale]; norm_num) hh.le

theorem ratio : σ*k < ν₀*k :=
  mul_lt_mul_of_pos_right H.gap H.exponent

theorem drift_gap {j : ℝ} (hj : k < j) : 1-j*(γ₀+3) < ν₀*k := by
  linarith only [H.scale,mul_pos (sub_pos.mpr hj)
    (show 0 < γ₀+3 by linarith [H.soft.1]),congrArg (fun x => x*k) H.sum]

omit H in
theorem inner (hM : 0 < M) :
    M*(M^(-k))^γ₀ * ((M^(-k))^3 * Morrey.price γ₀) =
      Morrey.price γ₀ * M^(1-k*(γ₀+3)) := by
  have h : M^(1-k*(γ₀+3)) = M * (M^(-k))^γ₀ * (M^(-k))^3 := by
    rw [← Real.rpow_mul hM.le,← Real.rpow_mul_natCast hM.le,
      show M * M^(-k*γ₀) = M^(1 + -k*γ₀) by rw [Real.rpow_add hM,Real.rpow_one],
      ← Real.rpow_add hM]
    congr 1
    push_cast
    ring
  rw [h]
  ring

omit H in
theorem outer (hM : 0 < M) : (M^(-k))^(-σ) = M^(σ*k) := by
  rw [← Real.rpow_mul hM.le,show -k * -σ = σ*k by ring]

theorem lower_scale (hM : 0 < M) :
    M*(M^(-k))^3 = (M^(-k))^(2+ν₀) * M^((ν₀-σ)*k) := by
  rw [← Real.rpow_mul_natCast hM.le,← Real.rpow_mul hM.le,← Real.rpow_add hM]
  have hs : 1 + -k*((3:ℕ):ℝ) = -k*(2+ν₀) + (ν₀-σ)*k := by
    push_cast
    linarith only [H.scale]
  rw [← hs,Real.rpow_add hM,Real.rpow_one]

end Balance


end FengWangKac.Boltzmann.Continuation.Partial
