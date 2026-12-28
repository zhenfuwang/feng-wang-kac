import FengWangKac.BoltzmannAppendixLiftEnvelope

/-! # Selecting all path bounds from the prior score bound and the fixed Gaussian estimates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

def recoilScale (c C s A L : ℝ) := 3*(jetScale c C s A + L)

theorem lift_height (hw : Weight f c C s A) (hl : 0 ≤ L)
    (hv : bracket z ≤ 3 * spanSize v z₀) :
    height C s f z ≤ (recoilScale c C s A L * spanSize v z₀)^2 := by
  have hh := hw.cost
  have hj := scale_one hw
  have hi : heightCost c C s A ≤ jetScale c C s A ^ 2 := by
    refine le_trans ?_ (le_self_pow₀ hj (by decide : 2 ≠ 0))
    unfold jetScale
    linarith
  refine (hw.upper _).trans ((mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hj) (bracket_pos _).le)
  unfold recoilScale
  linarith only [mul_le_mul_of_nonneg_left hv (zero_le_one.trans hj),
    mul_nonneg hl (span_pos v z₀).le]

theorem lift_logarithm (hw : Weight f c C s A) (hg : ScoreSize f L)
    (v : Velocity) (hx : 0 < z₀.1) (ht : θ ∈ Icc (0:ℝ) (π/2)) :
    |log (shiftRatio f v z₀ θ)| ≤ 2 * (recoilScale c C s A L * spanSize v z₀) * z₀.1 * θ := by
  have h := hg.increment (raised_span v hx ht)
    ((span_left v z₀).trans (by linarith [span_pos v z₀] : spanSize v z₀ ≤ 3 * spanSize v z₀))
  rw [shiftRatio,log_div (hw.pos _).ne' (hw.pos _).ne']
  refine h.trans ?_
  rw [raised,add_sub_cancel_left]
  have ht' := ht.1
  have hr := span_pos v z₀
  have hl := hg.nonneg
  refine (mul_le_mul_of_nonneg_left (recoil_distance hx ht) (by positivity)).trans ?_
  unfold recoilScale
  have hj := zero_le_one.trans (scale_one hw)
  linarith only [show 0 ≤ jetScale c C s A * spanSize v z₀ * z₀.1 * θ by positivity]

theorem lift_choice (hw : Weight f c C s A) (hg : ScoreSize f L)
    (hz : ζ ∈ Ioc (0:ℝ) 1)
    (hc : ∀ v : Velocity, ∀ x : Spin, ∀ θ ∈ Icc 0 (aperture ζ v),
      2 * (recoilScale c C s A L * spanSize v x)^2 * θ ≤ s/2 * bracket (partner v x)^2)
    (v : Velocity) (hx : 0 < z₀.1) :
    LiftBounds f C s v z₀ (aperture ζ v) (recoilScale c C s A L * spanSize v z₀)
      (amplification s (partner v z₀)) := by
  have hl := hg.nonneg
  have hn := scale_one hw
  have hs : 1 ≤ recoilScale c C s A L := by unfold recoilScale; linarith
  have hp := span_pos v z₀
  have hu : spanSize v z₀ ≤ recoilScale c C s A L * spanSize v z₀ :=
    le_mul_of_one_le_left hp.le hs
  have hi : Site v z₀ (π/2) := ⟨hx,half_pos pi_pos,le_rfl⟩
  have hr := hi.speed.trans hu
  have ht := ((aperture_le hz.1.le v).trans hz.2).trans
    (by simpa using Real.sin_le (half_pos Real.pi_pos).le : (1:ℝ) ≤ π/2)
  have hh (z : Velocity) (hz : bracket z ≤ spanSize v z₀) :
      ‖slope f z‖ ≤ recoilScale c C s A L * spanSize v z₀ :=
    (hg.first z).trans (mul_le_mul (by unfold recoilScale; linarith) hz (bracket_pos z).le
      (zero_le_one.trans hs))
  have hm : spanSize v z₀ ≤ 3 * spanSize v z₀ := by linarith only [hp]
  refine ⟨hx,ht,(span_one _ _).trans hu,hr,one_le_exp (mul_nonneg (half_pos hw.bounds.decay).le
    (sq_nonneg _)),lift_height hw hl ((span_left _ _).trans hm),
    lift_height hw hl ((span_right _ _).trans hm),hh _ (span_left _ _),hh _ (span_right _ _),
    fun _ h => lift_height hw hl (raised_span v hx (Icc_subset_Icc_right ht h)),
    fun _ h => lift_logarithm hw hg v hx (Icc_subset_Icc_right ht h),?_⟩
  intro θ hθ
  rw [amplification,← log_le_iff_le_exp (shift_positive hw v z₀ θ)]
  refine (le_abs_self _).trans ((lift_logarithm hw hg v hx (Icc_subset_Icc_right ht hθ)).trans ?_)
  refine le_trans ?_ (hc v z₀ θ hθ)
  have hn' := hp.trans_le hu
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hn'.le) hθ.1]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
