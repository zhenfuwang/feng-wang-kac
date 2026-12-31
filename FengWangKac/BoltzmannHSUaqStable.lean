import FengWangKac.BoltzmannHSUapFlow

/-! # Openness of smoothed test admissibility under strong density approximation -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open Fluctuation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
theorem remote_inverse_bound (hd : 0 < δ) (v : Velocity) :
    remote δ v * inverse v ≤ (δ^2)⁻¹ := by
  rw [remote]
  split_ifs with h
  · rw [one_mul,inverse]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le h 2)
  rw [zero_mul]
  positivity

theorem density_difference (hg : Density g) (hh : Density h) :
    Expected volume (fun v => |g v - h v|) (velocityL1 g h) :=
  ⟨(hg.integrable.sub' hh.integrable).abs,le_rfl⟩

theorem Low.add_distance (ha : Low ψ h δ K) (hd : 0 < δ) (hh : Density h)
    (hg : Density g) (hl : (δ^2)⁻¹ * velocityL1 g h ≤ 1) :
    Low ψ g δ (K+1) := by
  refine ⟨ha.meas,ha.range,fun w => ?_⟩
  have hu := (density_difference hg hh).scale (show 0 ≤ (δ^2)⁻¹ by positivity)
  have hm : Measurable (fun v : Velocity => v - w) := measurable_id.sub measurable_const
  refine ((ha.far w).add hu).trans (add_le_add_left hl K) |>.mono
    ((((remote_meas δ).comp hm).mul (inverse_meas.comp hm)).mul (ha.meas.mul hg.measurable))
    (fun v => mul_nonneg (mul_nonneg (remote_nn _ _) (inverse_nn _))
      (mul_nonneg (ha.range _).1 (hg.nonneg _))) (fun v => ?_)
  rw [← sub_le_iff_le_add',← mul_sub,← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_abs_self _) (ha.range v).1)
    (mul_nonneg (remote_nn δ (v-w)) (inverse_nn _))).trans ?_
  exact mul_le_mul (remote_inverse_bound hd _)
    (mul_le_of_le_one_left (abs_nonneg _) (ha.range v).2)
    (mul_nonneg (ha.range v).1 (abs_nonneg _)) (by positivity)

theorem Smoothing.spread_distance {η : Velocity → ℝ} (he : Smoothing η K M) (hh : Density h)
    (hg : Density g) (w : Velocity) :
    spread η g w - spread η h w ≤ K * velocityL1 g h := by
  have hK := (he.range 0).1.trans (he.range 0).2
  have hu := (density_difference hg hh).scale hK
  rw [spread,spread,← integral_sub (he.spread_bound hg w).integrable
    (he.spread_bound hh w).integrable]
  refine (integral_mono ((he.spread_bound hg w).integrable.sub'
    (he.spread_bound hh w).integrable) hu.integrable fun v => ?_).trans hu.le
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (he.range _).1).trans
    (mul_le_mul_of_nonneg_right (he.range _).2 (abs_nonneg _))

theorem Admissible.eventually (ha : Admissible n h ϕ δ K M) (hd : 0 < δ)
    (hh : Density h) (hg : ∀ i, Density (seq i))
    (hl : Tendsto (fun i => velocityL1 (seq i) h) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Admissible n (seq i) ϕ δ (K+1) (M+1) := by
  have he (C : ℝ) : ∀ᶠ i in atTop, C * velocityL1 (seq i) h ≤ 1 :=
    (hl.const_mul C).eventually (ge_mem_nhds (by simp))
  filter_upwards [he (δ^2)⁻¹,he (scale (n+1) δ)] with i hi hi'
  refine ⟨ha.unit,ha.low.add_distance hd hh (hg i) hi,add_nonneg ha.bounded zero_le_one,
    fun y => ?_⟩
  have h₁ := ((smoothing_kernel (n+1) hd).spread_distance hh (hg i) y).trans hi'
  have h₂ := mul_le_mul_of_nonneg_left h₁ (ha.unit.range y).1
  rw [mul_sub,mul_one] at h₂
  linarith only [h₂,ha.control y,(ha.unit.range y).2]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
