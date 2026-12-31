import FengWangKac.BoltzmannHSEoCollision

/-! # Singular frequency at the natural supercritical length -/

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

theorem unweighted (hγ : VerySoft γ) (hf : PositiveDensity f)
    (hc : Continuous f) (hm : ∀ w, f w ≤ f v) :
    loss γ f v ≤ 1 + f v * Morrey.price γ := by
  have h₁ : Expected volume (fun z => f (v-z)) 1 :=
    ⟨(integrable_comp_sub_left _ v).mpr hf.integrable,by rw [integral_sub_left_eq_self,hf.mass]⟩
  have h₂ : Expected volume (localPower γ) (Morrey.price γ) :=
    ⟨hγ.localPower_integrable,le_rfl⟩
  have h₃ : Expected (powerLaw γ) (fun z => f (v-z)) (1 + f v*Morrey.price γ) := by
    rw [powerLaw_expected]
    refine (h₁.add (h₂.scale (hf.pos v).le)).mono (by fun_prop)
      (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le) ?_
    intro z
    by_cases hz : ‖z‖ < 1
    · rw [localPower,indicator_of_mem (show ‖z‖ ∈ Iio 1 from hz),mul_comm]
      exact le_add_of_nonneg_of_le (hf.pos _).le (mul_le_mul_of_nonneg_right (hm _)
        (by positivity))
    exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (hf.pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hz) (by linarith [hγ.2])))
      (mul_nonneg (hf.pos _).le (localPower_nonneg _ _))
  exact (spinLaw_expected γ 0 (hc.measurable.comp (measurable_const.sub measurable_id)) h₃).le

theorem power_order (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ)
    (z : Velocity) : ‖z‖^γ ≤ 1+‖z‖^γ₀ := by
  rcases (norm_nonneg z).eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (by linarith [hγ.2] : γ ≠ 0),
      Real.zero_rpow (by linarith [hγ₀.2] : γ₀ ≠ 0)]
    norm_num
  rcases le_total ‖z‖ 1 with h₁|h₁
  · exact (Real.rpow_le_rpow_of_exponent_ge h h₁ he).trans (le_add_of_nonneg_left zero_le_one)
  exact (Real.rpow_le_one_of_one_le_of_nonpos h₁ (by linarith [hγ.2] : γ ≤ 0)).trans
    (le_add_of_nonneg_right (by positivity))

theorem frequency (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ)
    (hσ : 0 < σ) (h : γ₀ + (2+ν₀) = -σ) (hf : PositiveDensity f)
    (hc : Continuous f) (hm : ∀ w, f w ≤ M) (hr : 0 < r)
    (hJ : 0 ≤ J) (hg : ∀ t, 0 < t → Morrey.mass v t f ≤ J*t^(2+ν₀)) :
    loss γ f v ≤ 1 + (M*r^γ₀ * (r^3 * Morrey.price γ₀) +
      Morrey.shells (2+ν₀) σ * J * r^(-σ) + (2/2:ℝ)^γ₀) := by
  have h₁ : Expected volume (fun z => f (v-z)) 1 :=
    ⟨(integrable_comp_sub_left _ v).mpr hf.integrable,by rw [integral_sub_left_eq_self,hf.mass]⟩
  have hp := (hf.pos v).trans_le (hm _)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2/2/r) (by norm_num : (1:ℝ)<2)
  have hi := Morrey.sum hγ₀ h hσ hf hc (show (0:ℝ)<2 by norm_num) hJ
    (fun t ht _ => hg t ht) hr ((div_lt_iff₀ hr).mp hn).le
    ((Morrey.scaled_price hγ₀ hr).scale (by positivity : 0 ≤ M*r^γ₀))
    (fun _ => mul_nonneg (by positivity) (localPower_nonneg _ _))
    (fun z hz => Morrey.local_loss hr (hm _) hz γ₀)
  refine (spinLaw_expected γ 0 (hc.measurable.comp (measurable_const.sub measurable_id))
    (powerLaw_expected.mpr ((h₁.add hi).mono (by fun_prop)
      (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le)
      (fun z => ?_)))).le
  have hx := mul_le_mul_of_nonneg_right (power_order hγ hγ₀ he z) (hf.pos (v-z)).le
  rwa [add_mul,one_mul] at hx


end FengWangKac.Boltzmann.Continuation.Partial
