import FengWangKac.BoltzmannSpatialFloorDrift

/-! # Gaussian lower bounds uniform under quadratic growth alone -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}

theorem contact_lower (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hG : CapMass.Growth f 0 K 2) (hK : 1 ≤ K)
    (hc : 0 < c₀) (ha : 0 < A₀) (h : Contact f c₀ A₀ v) (hv : f v ≤ bell c₀ A₀ v) :
    -(SpatialFloor.fee b K*(1+A₀))*bell c₀ A₀ v ≤ softQ b γ f v := by
  have hp : 0 < bell c₀ A₀ v := mul_pos hc (exp_pos _)
  have ht : Spread.Touch f v ((1+A₀)*bell c₀ A₀ v) := by
    refine ⟨hv.trans (le_mul_of_one_le_left hp.le (by linarith)),fun z => ?_⟩
    linarith only [h.average hc.le z,mul_nonneg hp.le (sq_nonneg ‖z‖)]
  linarith only [collision ht hf hb.folded hγ hG hK]

theorem propagate (h : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hG : ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) 0 K 2) (hK : 1 ≤ K)
    (hc : 0 < c₀) (ha : 0 < A₀) (hi : ∀ v, bell c₀ A₀ v ≤ u 0 v)
    (hd : SpatialFloor.fee b K*(1+A₀) < d)
    (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) : bell (Decay.amplitude c₀ d t) A₀ v ≤ u t v := by
  have hp := (mul_nonneg (fee_pos b hK).le (show 0 ≤ 1+A₀ by positivity)).trans hd.le
  have hj : ContinuousOn (Decay.difference u c₀ A₀ d) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    (joint h).sub (show Continuous (fun z : ℝ × Velocity =>
      bell (Decay.amplitude c₀ d z.1) A₀ z.2) by unfold bell Decay.amplitude; fun_prop).continuousOn
  have hl (r) (hr : r ∈ Icc (0:ℝ) T) (w : Velocity) :
      -bell c₀ A₀ w ≤ Decay.difference u c₀ A₀ d (r,w) := by
    have he := amplitude_mono hc.le hp hr.1
    simp only [Decay.amplitude,mul_zero,exp_zero,mul_one] at he
    have hh : bell (Decay.amplitude c₀ d r) A₀ w ≤ bell c₀ A₀ w :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    change -bell c₀ A₀ w ≤ u r w - bell (Decay.amplitude c₀ d r) A₀ w
    linarith only [hh,(h.slice _ hr).density.pos w]
  by_contra! hv
  obtain ⟨r,hr,w,hw,hmin⟩ := attained hj ha hl ht
    (show Decay.difference u c₀ A₀ d (t,v) < 0 from sub_neg.mpr hv)
  have hr' : 0 < r := by
    rcases hr.1.eq_or_lt with he|he
    · subst r
      simp only [Decay.difference,Decay.amplitude,mul_zero,exp_zero,mul_one] at hw
      linarith only [hw,hi w]
    exact he
  have htr := amplitude_pos hc d r
  have hh : Contact (u r) (Decay.amplitude c₀ d r) A₀ w := hmin r hr
  have hq := contact_lower (h.slice r hr) hb hγ (hG r hr) hK htr ha hh (sub_neg.mp hw).le
  have he := derivative_at_minimum (P := fun y => Decay.difference u c₀ A₀ d (y,w)) hr' hr.2
    ((time_within h hb.folded hγ hr w).sub (gaussian_derivative w c₀ d A₀ r).hasDerivWithinAt)
    (fun y hy => hmin y hy w)
  have hu : 0 < bell (Decay.amplitude c₀ d r) A₀ w := mul_pos htr (exp_pos _)
  linarith only [he,hq,mul_lt_mul_of_pos_right hd hu]

end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
