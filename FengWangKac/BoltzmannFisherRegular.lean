import FengWangKac.BoltzmannFisherResidual

/-! # Fisher monotonicity for the integrated equation with locally Lipschitz scores -/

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

/-- No positive-time classical regularity or decay of higher derivatives is needed. -/
theorem regular_antitone (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    AntitoneOn (fun t => information (u t)) (Icc 0 T) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with he|hlt
  · rw [he]
  by_contra! hh
  change information (u s) < information (u t) at hh
  obtain ⟨ε,hε,he⟩ := exists_between (div_pos (sub_pos.mpr hh) (sub_pos.mpr hlt))
  have hε' := (lt_div_iff₀ (sub_pos.mpr hlt)).mp he
  have hc := (Approximation.information_continuous hu).mono (Icc_subset_Icc hs.1 ht.2)
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le)
    (hc.sub ((continuousOn_const (c := ε)).mul continuousOn_id))
  have hsr : s < r := by
    refine lt_of_le_of_ne hr.1 ?_
    intro h
    subst r
    have hz : information (u t) - ε*t ≤ information (u s) - ε*s :=
      hm (right_mem_Icc.mpr hlt.le)
    linarith only [hz,hε']
  have hr' : r ∈ Ioc 0 T := ⟨hs.1.trans_lt hsr,hr.2.trans ht.2⟩
  have he' := (Approximation.residual hu hb.folded hγ hr').const_mul ((4*L)^2+6*(4*L))
  rw [mul_zero] at he'
  apply hε.not_ge
  apply ge_of_tendsto he'
  filter_upwards [Ioo_mem_nhdsLT hsr] with y hy
  have hh' : information (u y) - ε*y ≤ information (u r) - ε*r :=
    hm (show y ∈ Icc s t from ⟨hy.1.le,hy.2.le.trans hr.2⟩)
  have hy' : y ∈ Icc 0 T := ⟨hs.1.trans hy.1.le,hy.2.le.trans hr'.2⟩
  have hp := sub_pos.mpr hy.2
  refine le_trans ?_ (Approximation.inequality (hu.slice r (Ioc_subset_Icc_self hr'))
    (hu.slice y hy') hb hγ hg hd (inv_pos.mpr hp).le)
  rw [inv_mul_eq_div,le_div_iff₀ hp]
  linarith only [hh']

def cubicCap (f : Velocity → ℝ) := sobolevFactor^6 *
  (∫ v, energyDensity (amplitude f) v)^3

theorem regular_cubic (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (ht : t ∈ Icc 0 T) :
    Expected volume (fun v => u t v^3) (cubicCap (u 0)) := by
  have he := regular_antitone hu hb hγ hg hd (left_mem_Icc.mpr hu.time) ht ht.1
  unfold information at he
  exact cubic_of_energy (hu.slice t ht) ⟨amplitude_energy_int (hu.slice t ht),
    le_of_mul_le_mul_left he (by norm_num : (0:ℝ) < 4)⟩

end Fisher

end FengWangKac.Boltzmann
