import FengWangKac.BoltzmannLandingGlobal
import FengWangKac.BoltzmannMixedDensityGlobal

/-! # Extending the range of critical weak density tests to the full spatial interval -/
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
namespace MassWindows
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)

theorem by_volume (hf : Density f) (hb : ∀ᵐ v, f v ≤ B)
    (hB : 0 < B) (hp : 1 < P) (ha : α ∈ Icc (0:ℝ) 3) :
    WeakBalls f P α (max (B^P*(π*4/3)) (B^(P-1))) := by
  intro R hR x M hM
  rcases le_total 1 R with hr|hr
  · apply (weak_balls_of_bound hf hb hB hp (show (0:ℝ) ∈ Ico (0:ℝ) 2 by
      constructor <;> norm_num) R hR x M hM).trans
    rw [Real.rpow_zero]
    exact mul_le_mul_of_nonneg_left (Real.one_le_rpow hr ha.1) (by positivity)
  by_cases hm : B ≤ M
  · have h' := hb.mono fun _ hv => not_lt.mpr (hv.trans hm)
    have he : volume {v | M < f v} = 0 := by simpa only [not_not] using ae_iff.mp h'
    rw [Measure.real,measure_mono_null (inter_subset_right (s := closedBall x R)) he,
      ENNReal.toReal_zero,mul_zero]
    positivity
  have hv : volume.real (closedBall x R ∩ {v | M < f v}) ≤ π*4/3*R^α := by
    refine (measureReal_mono inter_subset_left measure_closedBall_lt_top.ne).trans ?_
    rw [volume_velocity_ball x hR.le,← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hR hr (by push_cast; exact ha.2)) (by positivity)
  exact (mul_le_mul (Real.rpow_le_rpow hM.le (lt_of_not_ge hm).le (by linarith : 0 ≤ P)) hv
    measureReal_nonneg (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem distribution_of_regular (hl : S.Limit φ u) (ht : 0 < T)
    (hp : 1 < P) (ha : α ∈ Icc (0:ℝ) 3) (hq : 0 < q)
    (h : Partial.LocallyBounded u T) : MixedDensity.Test u T P α q := by
  obtain ⟨d,hd,M,hM,hm⟩ := h
  let s := max 0 (T-d/2)
  have hs : s ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (by linarith)⟩
  let K := max (M^P*(π*4/3)) (M^(P-1))
  have hk : 0 < K := by unfold K; positivity
  refine ⟨s,hs,K^q*(T-s),mul_pos (by positivity) (sub_pos.mpr hs.2),?_⟩
  intro R hR L hL A hA
  let E := above u s T P R L (A*R^α)
  rcases E.eq_empty_or_nonempty with he|⟨t,htt,x,hx⟩
  · rw [show above u s T P R L (A*R^α) = ∅ from he,measureReal_empty,mul_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hs.2.le)
  have hf := hl.density t (hs.1.trans htt.1.le)
  have hw := by_volume hf (hm t (by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hd,(le_max_right _ _).trans_lt htt.1,htt.2])) hM hp ha
  have hA' : A ≤ K := (lt_of_mul_lt_mul_right
    (hx.trans_le (hw _ hR x _ hL)) (Real.rpow_nonneg hR.le α)).le
  have he := measureReal_mono (μ := volume) (show E ⊆ Ioo s T from fun _ he => he.1)
    measure_Ioo_lt_top.ne
  rw [Real.volume_real_Ioo_of_le hs.2.le] at he
  exact mul_le_mul (Real.rpow_le_rpow hA.le hA' hq.le) he measureReal_nonneg (by positivity)

end MassWindows
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
