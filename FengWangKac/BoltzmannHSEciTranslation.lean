import FengWangKac.BoltzmannHSEchFrame

/-! # Translated marginals and cubic interpolation in the gain term -/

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
def accent (f : Velocity → ℝ) (h z : Velocity) :=
  |f z - f (z-h)| + ‖h‖*(f z + (f z^3 + f (z-h)^3))

theorem accent_meas (hf : Density f) (h : Velocity) : Measurable (accent f h) := by
  unfold accent
  have := hf.measurable
  fun_prop

theorem accent_nn (hf : Density f) (h z : Velocity) : 0 ≤ accent f h z := by
  have := hf.nonneg z
  have := hf.nonneg (z-h)
  unfold accent
  positivity

theorem accent_price (hg : Patch g X M) (ht : Relaxation.TranslationBound g K)
    (h : Velocity) : Expected volume (accent g h) (‖h‖*(K+1+2*M)) := by
  have hm : Expected volume g 1 := ⟨hg.integrable,hg.mass.le⟩
  have hh : Expected volume (fun z => g (z-h)^3) M :=
    ⟨hg.cubic.integrable.comp_sub_right h,
      (integral_sub_right_eq_self (fun z => g z^3) h).trans_le hg.cubic.le⟩
  have he : Expected volume (fun z => |g z-g (z-h)|) (‖h‖*K) := by
    refine ⟨(hg.integrable.sub (hg.integrable.comp_sub_right h)).abs,?_⟩
    simp_rw [abs_sub_comm (g _) (g (_-h))]
    exact ht h
  exact (he.add ((hm.add (hg.cubic.add hh)).scale (norm_nonneg h))).trans (le_of_eq (by ring))

theorem one_leg (ha : 0 ≤ a) (hb : 0 ≤ B) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    r * (|a-c| * B) ≤ |a-c| + r^2*(a^3+c^3+B^3) := by
  have hy : |a-c| * B^2 ≤ a^3+c^3+B^3 := by
    rcases le_total a c with he|he
    · rw [abs_of_nonpos (sub_nonpos.mpr he)]
      linarith only [mul_nonneg ha (sq_nonneg B),pow_nonneg ha 3,
        mul_nonneg (sub_nonneg.mpr he) (sq_nonneg B),
        mul_nonneg (sq_nonneg (c-B)) (add_nonneg hc (mul_nonneg zero_le_two hb)),
        mul_nonneg (sq_nonneg c) hb,pow_nonneg hc 3,pow_nonneg hb 3,
        mul_nonneg hc (sq_nonneg B)]
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [mul_nonneg hc (sq_nonneg B),pow_nonneg hc 3,
      mul_nonneg (sq_nonneg (a-B)) (add_nonneg ha (mul_nonneg zero_le_two hb)),
      pow_nonneg ha 3,pow_nonneg hb 3,mul_nonneg ha (sq_nonneg B)]
  linarith only [mul_nonneg (abs_nonneg (a-c)) (sq_nonneg (r*B-1)),
    mul_le_mul_of_nonneg_left hy (sq_nonneg r),mul_nonneg hr
      (mul_nonneg (abs_nonneg (a-c)) hb)]

theorem gain_move (hg : Density g) (v w h : Velocity) :
    √‖h‖ * |g v*g w - g (v-h)*g (w-h)| ≤
      2 * (accent g h v + accent g h w) := by
  have he := abs_sub_le (g v*g w) (g (v-h)*g w) (g (v-h)*g (w-h))
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (hg.nonneg w),
    abs_of_nonneg (hg.nonneg (v-h)),mul_comm (g (v-h)) |g w-g (w-h)|] at he
  refine (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans ?_
  have h₁ := one_leg (hg.nonneg v) (hg.nonneg w) (hg.nonneg (v-h)) (sqrt_nonneg ‖h‖)
  have h₂ := one_leg (hg.nonneg w) (hg.nonneg (v-h)) (hg.nonneg (w-h)) (sqrt_nonneg ‖h‖)
  rw [Real.sq_sqrt (norm_nonneg _)] at h₁ h₂
  unfold accent
  linarith only [h₁,h₂,abs_nonneg (g v-g (v-h)),abs_nonneg (g w-g (w-h)),
    mul_nonneg (norm_nonneg h) (hg.nonneg v),mul_nonneg (norm_nonneg h) (hg.nonneg w),
    mul_nonneg (norm_nonneg h) (pow_nonneg (hg.nonneg v) 3),
    mul_nonneg (norm_nonneg h) (pow_nonneg (hg.nonneg (w-h)) 3)]

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
