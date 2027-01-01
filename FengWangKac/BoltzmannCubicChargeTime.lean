import FengWangKac.BoltzmannCubicChargeLimit

/-! # Propagation under a bounded moment and the actual cubic integral -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted
namespace CubicCharge
variable {γ₀ : ℝ}

theorem left_comparison (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hν : ν₀ < 1) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ht : t ∈ Ioc 0 T) (hj : HasDerivWithinAt J d (Icc 0 T) t)
    (hm : ∀ᶠ s in 𝓝[<] t, info j₀ (u s) + J s ≤ info j₀ (u t) + J t) :
    0 ≤ d + expense j₀ b γ (u t) - diss j₀ b γ (u t)/4 := by
  have hr : Ico 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1,h.2.le.trans ht.2⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico (0:ℝ) t by simp)).mp
    (hj.mono hr)
  rw [nhdsWithin_Ico_eq_nhdsLT ht.1] at hh
  have he := (residual_time j₀ hu hb.folded hγ ht).const_mul (scale j₀ (4*L))
  rw [mul_zero] at he
  have hl := ((hh.add_const (expense j₀ b γ (u t))).sub_const (diss j₀ b γ (u t)/4)).add he
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [Ico_mem_nhdsLT ht.1,hm] with s hs hh'
  have hp := sub_pos.mpr hs.2
  have hi := inequality j₀ (hu.slice t (Ioc_subset_Icc_self ht))
    (hu.slice s (hr hs)) hb hγ hν hg hd (inv_pos.mpr hp).le
  have ht' := mul_le_mul_of_nonneg_left (show J s - J t ≤ info j₀ (u t)-info j₀ (u s)
    by linarith only [hh']) (inv_pos.mpr hp).le
  rw [slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub,← inv_mul_eq_div]
  linarith only [hi,ht']

theorem exponential
    (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hν : ν₀ < 1) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : ∀ t ∈ Icc 0 T, expense j₀ b γ (u t) ≤ B * (1 + (info j₀) (u t)))
    (ht : t ∈ Icc 0 T) :
    1 + (info j₀) (u t) ≤ (1 + (info j₀) (u 0)) * exp ((B+1)*t) := by
  let H (s : ℝ) := 1 + (info j₀) (u s)
  let M := B + 1
  have hs : ContinuousOn H (Icc 0 t) :=
    continuousOn_const.add (((info_continuous j₀) hu).mono (Icc_subset_Icc_right ht.2))
  have he : Continuous (fun s : ℝ => exp (M*s)) := by fun_prop
  obtain ⟨r,hr,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1)
    (hs.div he.continuousOn (fun s _ => (exp_pos _).ne'))
  rcases hr.1.eq_or_lt with h0|hr'
  · have h : H t / exp (M*t) ≤ H r / exp (M*r) := hh (right_mem_Icc.mpr ht.1)
    rw [← h0,mul_zero,exp_zero,div_one] at h
    exact (div_le_iff₀ (exp_pos _)).mp h
  exfalso
  let J (s : ℝ) := H r / exp (M*r) * exp (M*s)
  have hj : HasDerivAt J (M * H r) r := by
    have h := (((hasDerivAt_id' r).const_mul M).exp).const_mul (H r / exp (M*r))
    convert h using 1
    field_simp
  have hm : ∀ᶠ s in 𝓝[<] r, J r - J s ≤ (info j₀) (u r) - (info j₀) (u s) := by
    filter_upwards [Ico_mem_nhdsLT hr'] with s h
    have hh' : H s / exp (M*s) ≤ H r / exp (M*r) := hh ⟨h.1,h.2.le.trans hr.2⟩
    have hs' : H s ≤ J s := (div_le_iff₀ (exp_pos _)).mp hh'
    have hJ : J r = H r := div_mul_cancel₀ _ (exp_pos _).ne'
    rw [hJ]
    unfold H at *
    linarith only [hs']
  have hr₀ : r ∈ Ioc 0 T := ⟨hr',hr.2.trans ht.2⟩
  have h₁ := left_comparison j₀ hu hb hγ hν hg hd hr₀
    (hj.neg.hasDerivWithinAt (s := Icc 0 T)) (by
      filter_upwards [hm] with s hs
      simp only [Pi.neg_apply]
      linarith only [hs])
  have hh' : M * H r ≤ B * (1 + (info j₀) (u r)) := by
    linarith only [h₁,hc r (Ioc_subset_Icc_self hr₀),
      diss_nonneg j₀ b γ (hu.slice _ (Ioc_subset_Icc_self hr₀)).density]
  unfold M H at hh'
  linarith only [hh',(info_nonneg j₀) (u r)]

end CubicCharge
end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
