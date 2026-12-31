import FengWangKac.BoltzmannPowerWeightPassage

/-! # Comparison and propagation for the weighted energy -/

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

theorem backward (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : s ∈ Ico 0 t) (ht : t ≤ T) (v : Velocity) :
    ‖(envelope j₀) v * |error b γ (u t) (u s) (t-s)⁻¹ v|‖ ≤
      2 * ((envelope j₀) v * bell (fluxConstant L C a b) (a/2/2) v) := by
  unfold envelope
  rw [mul_assoc _ _ |error b γ (u t) (u s) (t-s)⁻¹ v|,norm_mul,
    Real.norm_of_nonneg ((weight_pos j₀) v).le]
  exact (mul_le_mul_of_nonneg_left (backward_bound hu hb hγ hs ht v)
    ((weight_pos j₀) v).le).trans_eq (by ring)

theorem residual_time (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Ioc 0 T) :
    Tendsto (fun s => (residual j₀) b γ (u t) (u s) (t-s)⁻¹) (𝓝[<] t) (𝓝 0) := by
  have ha := hu.initial.bounds.decay
  have hm := (envelope_bell j₀) (half_pos (half_pos ha)) (fluxConstant L C a b)
  have he : Tendsto
      (fun s => ∫ v, (envelope j₀) v * |error b γ (u t) (u s) (t-s)⁻¹ v|)
      (𝓝[<] t) (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hm.const_mul 2)
      (ae_of_all _ fun v => ?_)
    · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ((residual_int j₀) (hu.slice t (Ioc_subset_Icc_self ht))
        (hu.slice s ⟨hs.1.le,hs.2.le.trans ht.2⟩) hb hγ _).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ae_of_all _ ((backward j₀) hu hb hγ ⟨hs.1.le,hs.2⟩ ht.2)
    have he := ((backward_limit hu hb hγ ht v).sub_const
      (softQ b γ (u t) v)).abs.const_mul ((envelope j₀) v)
    rw [sub_self,abs_zero,mul_zero] at he
    exact he
  rw [integral_zero] at he
  exact he

variable {j₀} in
theorem WorkBound.comparison (hw : (WorkBound j₀) b γ ν₀ K m)
    (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (ht : t ∈ Ioc 0 T) {J : ℝ → ℝ} (hj : HasDerivAt J d t)
    (hm : ∀ᶠ s in 𝓝[<] t, J t - J s ≤ (info j₀) (u t) - (info j₀) (u s)) :
    d ≤ (charge j₀) K m (u t) := by
  have he := ((residual_time j₀) hu hb.folded hγ ht).const_mul ((scale j₀) (4*L))
  have hr := he.const_add ((charge j₀) K m (u t))
  rw [mul_zero,add_zero] at hr
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hj).1 hr
  filter_upwards [Ico_mem_nhdsLT ht.1,hm] with s hs h
  have hp := (inv_pos.mpr (sub_pos.mpr hs.2)).le
  have hi := hw.inequality (hu.slice t (Ioc_subset_Icc_self ht))
    (hu.slice s ⟨hs.1,hs.2.le.trans ht.2⟩) hb hγ hp
  rw [slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub,← inv_mul_eq_div]
  exact (mul_le_mul_of_nonneg_left h hp).trans hi

variable {j₀} in
theorem WorkBound.exponential (hw : (WorkBound j₀) b γ ν₀ K m)
    (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hc : ∀ t ∈ Icc 0 T, (charge j₀) K m (u t) ≤ B * (1 + (info j₀) (u t)))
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
  have hh' := (hw.comparison hu hb hγ hr₀ hj hm).trans (hc r (Ioc_subset_Icc_self hr₀))
  unfold M H at hh'
  linarith only [hh',(info_nonneg j₀) (u r)]

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
