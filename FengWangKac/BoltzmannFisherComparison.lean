import FengWangKac.BoltzmannFisherContinuity

/-! # Comparison by differentiable lower supports with nonpositive slope -/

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
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

/-- A left maximum after subtracting a linear function forces the derivative
of any touching lower test to be at least the slope of that line. -/
theorem contact_slope {J : ℝ → ℝ} (hs : r ∈ Ioc s t)
    (hm : IsMaxOn (fun x => H x - ε*x) (Icc s t) r) (he : J r = H r)
    (hl : ∀ x ∈ Icc s t, J x ≤ H x) (hd : HasDerivAt J d r) : ε ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Icc_mem_nhdsLT_of_mem hs,self_mem_nhdsWithin] with x hx hxr
  rw [slope_def_field,he]
  apply (le_div_iff_of_neg (sub_neg.mpr (mem_Iio.mp hxr))).mpr
  have hh : H x - ε*x ≤ H r - ε*r := hm hx
  linarith only [hh,hl x hx]

theorem compare (hst : s ≤ t) (hc : ContinuousOn H (Icc s t))
    (hs : ∀ r ∈ Ioc s t, ∃ J d, J r = H r ∧ (∀ x ∈ Icc s t, J x ≤ H x) ∧
      HasDerivAt J d r ∧ d ≤ 0) : H t ≤ H s := by
  rcases hst.eq_or_lt with he | hlt
  · rw [he]
  by_contra! hh
  obtain ⟨ε,he,he'⟩ := exists_between (div_pos (sub_pos.mpr hh) (sub_pos.mpr hlt))
  have hh' := (lt_div_iff₀ (sub_pos.mpr hlt)).mp he'
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
    (hc.sub ((continuousOn_const (c := ε)).mul continuousOn_id))
  have hsr : s < r := by
    refine lt_of_le_of_ne hr.1 ?_
    intro h
    subst r
    have hz : H t - ε*t ≤ H s - ε*s := hm (right_mem_Icc.mpr hst)
    linarith only [hh',hz]
  obtain ⟨J,d,hj,hl,hd,h₀⟩ := hs r ⟨hsr,hr.2⟩
  exact he.not_ge ((contact_slope ⟨hsr,hr.2⟩ hm hj hl hd).trans h₀)

end Fisher

end FengWangKac.Boltzmann
