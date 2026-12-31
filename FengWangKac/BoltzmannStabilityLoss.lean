import FengWangKac.BoltzmannStabilityKernel
import FengWangKac.BoltzmannHSEzGrowth

/-! # Control of the nonlinear collision frequency by distance to a bounded reference -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Stability

variable {γ₀ γ₁ γ₂ : ℝ}

theorem loss_point (hγ : VerySoft γ) (he : γ₀ ≤ γ) (hN : 0 < K)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hM : X ≤ M) (hC : Y ≤ C) (z : Velocity) :
    ‖z‖^γ * X ≤ X + C * localPower γ₀ z +
      K * |X-Y| + M * surplus γ₀ K z := by
  have hc := hy.trans hC
  have hm := hx.trans hM
  have hs := surplus_nonneg γ₀ K z
  have hj := localPower_nonneg γ₀ z
  by_cases hr : ‖z‖ < 1
  · have ha : ‖z‖^γ ≤ localPower γ₀ z := by
      have h := local_le hγ he z
      rwa [localPower,indicator_of_mem (show ‖z‖ ∈ Iio (1:ℝ) from hr)] at h
    have hb : localPower γ₀ z ≤ K + surplus γ₀ K z :=
      sub_le_iff_le_add'.mp (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_right ha hx).trans ?_
    rcases le_total X Y with h|h
    · have hh := mul_le_mul_of_nonneg_right (h.trans hC) hj
      linarith only [hh,hx,mul_nonneg hN.le (abs_nonneg (X-Y)),mul_nonneg hm hs]
    have h₁ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_right (show X-Y ≤ M by linarith) hs
    have h₃ := mul_le_mul_of_nonneg_right hC hj
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [h₁,h₂,h₃,hx]
  have h := Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hr) hγ.nonpos
  linarith only [mul_le_mul_of_nonneg_right h hx, mul_nonneg hc hj,
    mul_nonneg hN.le (abs_nonneg (X-Y)),mul_nonneg hm hs]

def base (γ₀ C : ℝ) := 2 + C * (∫ z, localPower γ₀ z)

theorem base_ge (γ₀ : ℝ) (hc : 0 ≤ C) : 1 ≤ base γ₀ C := by
  have h : 0 ≤ ∫ z, localPower γ₀ z := integral_nonneg (localPower_nonneg γ₀)
  unfold base
  linarith [mul_nonneg hc h]

theorem loss_bound (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ)
    (hN : 0 < K) (hs : Expected volume (surplus γ₀ K) δ)
    (hf : PositiveDensity f) (hc : Continuous f) (hg : Integrable g)
    (hp : ∀ y, 0 ≤ g y) (hC : ∀ y, g y ≤ C) (hm : ∀ y, f y ≤ M)
    (hl : velocityL1 f g ≤ 1/K) (v : Velocity) :
    loss γ f v ≤ base γ₀ C + M * δ := by
  have ha : Expected volume (fun z => f (v-z)) 1 :=
    ⟨(integrable_comp_sub_left _ v).mpr hf.integrable,by rw [integral_sub_left_eq_self,hf.mass]⟩
  have hb : Expected volume (fun z => |f (v-z) - g (v-z)|) (1/K) := by
    refine ⟨(integrable_comp_sub_left (fun z => |f z - g z|) v).mpr
      (hf.integrable.sub' hg).abs, ?_⟩
    rw [integral_sub_left_eq_self (fun z => |f z - g z|)]
    exact hl
  have hk : Expected volume (localPower γ₀) (∫ z, localPower γ₀ z) :=
    ⟨hγ₀.localPower_integrable,le_rfl⟩
  have hu := (((ha.add (hk.scale ((hp 0).trans (hC 0)))).add (hb.scale hN.le)).add
    (hs.scale ((hf.pos 0).le.trans (hm 0))))
  have hi : Expected (powerLaw γ) (fun z => f (v-z)) (base γ₀ C + M*δ) := by
    rw [powerLaw_expected,base,show (2:ℝ) + C * (∫ z, localPower γ₀ z) =
      1 + C * (∫ z, localPower γ₀ z) + K * (1/K) by field_simp; ring]
    exact hu.mono (by fun_prop)
      (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le)
      (fun z => loss_point hγ he hN (hf.pos _).le (hp _) (hm _) (hC _) z)
  exact (spinLaw_expected γ 0 (hc.measurable.comp (measurable_const.sub measurable_id)) hi).le

end Stability
end Continuation
end FengWangKac.Boltzmann
