import FengWangKac.BoltzmannAppendixFaint

/-! # The complementary velocity regions have Gaussian decay for different reasons -/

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

structure FaintRegion (f : Velocity → ℝ) (C s : ℝ) (v : Velocity) (x : Spin) (θ : ℝ) : Prop where
  span : spanSize v x ≤ 4 * bracket (partner v x)
  gain : ratio f v x θ ≤ faint C s (partner v x)

theorem Site.outside (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hd : threshold c C s A * bracket v ≤ spanSize v z₀) :
    FaintRegion f C s v z₀ θ := by
  have h₂ := threshold_lower hw
  have hs := hw.bounds.decay
  have hv := bracket_pos v
  have hx : bracket v ≤ bracket (partner v z₀) := by
    unfold spanSize at hd
    linarith only [hd,mul_le_mul_of_nonneg_right h₂ hv.le]
  have hy : (threshold c C s A - 1) * bracket v ^ 2 ≤ bracket (partner v z₀)^2 := by
    unfold spanSize at hd
    linarith only [mul_le_mul_of_nonneg_right hd hv.le,
      mul_le_mul_of_nonneg_left hx (bracket_pos (partner v z₀)).le]
  have hm : 2 * heightCost c C s A ≤ s * (threshold c C s A - 1) := by
    refine le_trans ?_ (threshold_price hw)
    unfold jetScale
    linarith only [hw.cost]
  have ht : 2*height C s f v ≤ s*bracket (partner v z₀)^2 := by
    linarith only [hw.upper v,mul_le_mul_of_nonneg_left hy hs.le,
      mul_le_mul_of_nonneg_right hm (sq_nonneg (bracket v))]
  refine ⟨by unfold spanSize; linarith only [hx,hv],?_⟩
  have hl := hw.pair v (post v z₀ θ) (other v z₀ θ)
  have hp : 0 < ratio f v z₀ θ := gainRatio_pos hw _ _ _
  refine (exp_log hp).symm.le.trans (exp_le_exp.mpr ?_)
  unfold ratio gainRatio
  linarith only [ht,hl,hw.coercive (post v z₀ θ),hw.coercive (other v z₀ θ),
    congrArg (s * ·) h.energy,mul_nonneg hs.le (sq_nonneg (bracket v))]

theorem Site.close (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hg : SlopeCap f C s K) (hk : 1 ≤ K)
    (hd : ¬ Separated v z₀ K (threshold c C s A)) : FaintRegion f C s v z₀ θ := by
  have hs := hw.bounds.decay
  have hr := h.radius
  have hp := span_pos v z₀
  have hl := zero_lt_one.trans_le (scale_one hw)
  have hh : threshold c C s A * √K * z₀.1 ≤ spanSize v z₀ := le_of_not_ge hd
  have hx : 2*z₀.1 ≤ spanSize v z₀ := by
    have he := mul_le_mul (threshold_lower hw) (Real.one_le_sqrt.mpr hk)
      zero_le_one (by linarith only [threshold_lower hw] : 0 ≤ threshold c C s A)
    rw [mul_one] at he
    exact (mul_le_mul_of_nonneg_right he hr.le).trans hh
  have hy := bracket_le_dist_add v (partner v z₀)
  rw [h.distance] at hy
  have ha : spanSize v z₀ ≤ 4*bracket (partner v z₀) := by
    unfold spanSize at hx ⊢
    linarith only [hy,hx]
  have hb := pow_le_pow_left₀ hp.le ha 2
  have hc : 64*jetScale c C s A ≤ s * threshold c C s A := by
    linarith only [threshold_price hw,hs]
  have hi := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ √K * z₀.1 * spanSize v z₀)
  have hj := mul_le_mul_of_nonneg_right hh (mul_pos hs hp).le
  have hg' := h.change_bound (score_size hw hg (zero_le_one.trans hk))
  have hm : changeLog f v z₀ θ ≤ s/2*bracket (partner v z₀)^2 := by
    have ht := mul_le_mul_of_nonneg_left h.narrow
      (by positivity : 0 ≤ 2*(jetScale c C s A * √K)*spanSize v z₀)
    linarith only [(le_abs_self _).trans hg',ht,hj,hi,mul_le_mul_of_nonneg_left hb hs.le]
  refine ⟨ha,?_⟩
  rw [ratio_eq hw,← exp_log (hw.pos (partner v z₀)),← exp_add,faint,exp_le_exp]
  have he := hw.coercive (partner v z₀)
  rw [height] at he
  linarith only [hm,he]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
