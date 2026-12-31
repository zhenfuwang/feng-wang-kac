import FengWangKac.BoltzmannHSEbeSymmetry

/-! # Interactions across the outer boundary of the near-pair region -/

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

theorem cross_zero (hr : 0 < r) (hL : 2 ≤ L)
    (hv : v ∉ closedBall x (L*r)) (he : speed (v,w) ≤ r) :
    tested b γ (smooth r) f x (v,w) = 0 := by
  rw [mem_closedBall,dist_eq_norm] at hv
  have h₀ : 2*r ≤ L*r := mul_le_mul_of_nonneg_right hL hr.le
  have hh (σ : Direction) : action b γ (smooth r) x (v,w) σ = 0 := by
    have hz := (shift_le_speed (v,w) σ).trans he
    have hi : r ≤ ‖v+shift (v,w) σ-x‖ := by
      have ht := norm_sub_norm_le (v-x) (v+shift (v,w) σ-x)
      rw [sub_sub_sub_cancel_right,show v-(v+shift (v,w) σ) = -shift (v,w) σ by abel,
        norm_neg] at ht
      linarith
    rw [action,swing_eq]
    simp only [smooth_zero hr hi,smooth_zero hr (show r ≤ ‖v-x‖ by linarith),
      sub_self,mul_zero]
  rw [tested,effect]
  simp only [hh,integral_zero,mul_zero]

theorem cross_point (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hr : 0 < r) (hL : 2 ≤ L)
    (hv : v ∉ closedBall x (L*r)) (hw : w ∈ closedBall x (L*r)) :
    tested b γ (smooth r) f x (v,w) ≤
      (G*r^(γ+1)/r * f w) * (closedBall x (16*L*r)).indicator f v := by
  by_cases hz : v ∈ closedBall x (16*L*r)
  · rw [indicator_of_mem hz]
    have hG := hb.size
    have hv' := hf.basic.nonneg v
    have hw' := hf.basic.nonneg w
    rcases le_total (speed (v,w)) r with he|he
    · rw [cross_zero hr hL hv he]
      positivity
    have hd : fee γ (v,w) ≤ r^(γ+1) :=
      Real.rpow_le_rpow_of_nonpos hr he (by linarith [hf.positive])
    rw [tested]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((hb.effect_bound (smooth_probe hr) γ x (v,w)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd hr.le) (by linarith))))
      (hf.basic.pair_nonneg _)).trans_eq ?_
    unfold product
    dsimp only
    ring
  rw [indicator_of_notMem hz,mul_zero,tested_support hb.folded (smooth_probe hr)
    (by linarith) γ hw hz]

theorem cross_integral (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hr : 0 < r) (hL : 2 ≤ L) (x : Velocity) :
    (∫ w in closedBall x (L*r), ∫ v in (closedBall x (L*r))ᶜ,
      tested b γ (smooth r) f x (v,w)) ≤
        (G*r^(γ+1)/r * (∫ v in closedBall x (16*L*r), f v)) *
        ∫ w in closedBall x (L*r), f w := by
  let E := closedBall x (L*r)
  let A := closedBall x (16*L*r)
  have hi := sub_prod (tested_int hb hγ hf (smooth_probe hr) x) Eᶜ E
  have hj := hf.basic.integrable.indicator
    (show MeasurableSet A from measurableSet_closedBall)
  rw [← integral_const_mul]
  refine integral_mono_ae hi.integral_prod_right (hf.basic.integrable.integrableOn.const_mul _) ?_
  filter_upwards [hi.prod_left_ae,ae_restrict_mem measurableSet_closedBall] with w he hw
  have hG := hb.size
  have hw' := hf.basic.nonneg w
  have hc : 0 ≤ G*r^(γ+1)/r * f w := by positivity
  refine (integral_mono_ae he (hj.integrableOn.const_mul (G*r^(γ+1)/r * f w)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with v hv
    exact cross_point hb hγ hf hr hL hv hw
  rw [integral_const_mul]
  have hb' := setIntegral_le_integral (s := Eᶜ) hj (ae_of_all _ (indicator_nonneg
    (fun v _ => hf.basic.nonneg v)))
  conv_rhs at hb' => rw [integral_indicator (show MeasurableSet A from measurableSet_closedBall)]
  exact (mul_le_mul_of_nonneg_left hb' hc).trans_eq (by unfold A; ring)

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
