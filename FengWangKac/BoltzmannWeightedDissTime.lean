import FengWangKac.BoltzmannWeightedDissTangent
import FengWangKac.BoltzmannCenterIntegrated

/-! # Integrated polynomially weighted dissipation without a strict sphere gap -/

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

theorem left_comparison (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hν : ν₀ < 1) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ht : t ∈ Ioc 0 T) (hj : HasDerivWithinAt J d (Icc 0 T) t)
    (hm : ∀ᶠ s in 𝓝[<] t, info j₀ (u s) + J s ≤ info j₀ (u t) + J t) :
    0 ≤ d + charge j₀ (2*PowerWeight.price j₀ b γ) 3 (u t) - diss j₀ b γ (u t)/4 := by
  have hr : Ico 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1,h.2.le.trans ht.2⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico (0:ℝ) t by simp)).mp
    (hj.mono hr)
  rw [nhdsWithin_Ico_eq_nhdsLT ht.1] at hh
  have he := (residual_time j₀ hu hb.folded hγ ht).const_mul (scale j₀ (4*L))
  rw [mul_zero] at he
  have hl := ((hh.add_const (charge j₀ (2*PowerWeight.price j₀ b γ) 3 (u t))).sub_const (diss j₀ b γ (u t)/4)).add he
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

theorem comparison (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hν : ν₀ < 1) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc₀ : ∀ t ∈ Icc 0 T, charge j₀ (2*PowerWeight.price j₀ b γ) 3 (u t) ≤ K)
    (hj : ∀ t ∈ Icc 0 T, HasDerivWithinAt J (diss j₀ b γ (u t)/4 - K) (Icc 0 T) t) :
    AntitoneOn (fun t => info j₀ (u t) + J t) (Icc 0 T) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with he|hlt
  · rw [he]
  by_contra! hh
  change info j₀ (u s) + J s < info j₀ (u t) + J t at hh
  obtain ⟨ε,hε,he⟩ := exists_between (div_pos (sub_pos.mpr hh) (sub_pos.mpr hlt))
  have hε' := (lt_div_iff₀ (sub_pos.mpr hlt)).mp he
  have hc := (info_continuous j₀ hu).mono (Icc_subset_Icc hs.1 ht.2)
  have hjc : ContinuousOn J (Icc 0 T) := fun x hx => (hj x hx).continuousWithinAt
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le)
    (hc.add ((hjc.mono (Icc_subset_Icc hs.1 ht.2)).sub
      ((continuousOn_const (c := ε)).mul continuousOn_id)))
  have hsr : s < r := by
    refine lt_of_le_of_ne hr.1 ?_
    intro h
    subst r
    have hz : info j₀ (u t) + (J t - ε*t) ≤ info j₀ (u s) + (J s - ε*s) :=
      hm (right_mem_Icc.mpr hlt.le)
    linarith only [hz,hε']
  have hr' : r ∈ Ioc 0 T := ⟨hs.1.trans_lt hsr,hr.2.trans ht.2⟩
  have hy := (hj r (Ioc_subset_Icc_self hr')).sub
    ((hasDerivWithinAt_id r (Icc 0 T)).const_mul ε)
  have hl := left_comparison j₀ hu hb hγ hν hg hd hr' hy (by
    filter_upwards [Ioo_mem_nhdsLT hsr] with x hx
    exact hm (show x ∈ Icc s t from ⟨hx.1.le,hx.2.le.trans hr.2⟩))
  linarith only [hl,hε,hc₀ r (Ioc_subset_Icc_self hr')]

theorem integrated (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hν : ν₀ < 1) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc₀ : ∀ t ∈ Icc 0 T, charge j₀ (2*PowerWeight.price j₀ b γ) 3 (u t) ≤ K)
    (ht : t ∈ Icc 0 T) :
    info j₀ (u t) + (∫ s in (0:ℝ)..t, diss j₀ b γ (u s))/4 ≤ info j₀ (u 0) + K*t := by
  let F := fun s => diss j₀ b γ (u s)
  have hc : ContinuousOn F (Icc 0 T) := diss_continuous j₀ hu hb.folded hγ
  have hh := comparison j₀ (J := fun y => (∫ r in (0:ℝ)..y, F r)/4 - K*y)
    hu hb hγ hν hg hd hc₀ (fun y hy => by
      simpa only [mul_one] using ((Center.primitive hc hy).div_const 4).sub
        ((hasDerivWithinAt_id y (Icc 0 T)).const_mul K))
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [intervalIntegral.integral_same,mul_zero,zero_div,sub_zero,add_zero] at hh
  unfold F at hh
  linarith only [hh]

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
