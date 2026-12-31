import FengWangKac.BoltzmannHSUafTemporal
import FengWangKac.BoltzmannHSUuBalance

/-! # An elementary chain rule for indefinite real integrals -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



variable {H J₁ U₁ V₁ Y Z₁ Y₀ Z₀ d₁ Φ Ψ : ℝ → ℝ} {r₀ : ℝ}

/-- Integral form of the derivative on a closed time interval. No continuity
of the velocity is assumed. -/
structure Primitive (H J₁ : ℝ → ℝ) (s t : ℝ) : Prop where
  ordered : s ≤ t
  integrable : IntervalIntegrable J₁ volume s t
  continuous : ContinuousOn H (Icc s t)
  change : ∀ a b, s ≤ a → a ≤ b → b ≤ t → H b - H a = ∫ r in a..b, J₁ r

theorem shrink_left {P : ℝ → Prop} (hx : y ∈ Ioc s t)
    (h : ∀ᶠ x in 𝓝[Icc s t] y, P x) :
    ∃ z ∈ Ico s y, ∀ x ∈ Icc z y, P x := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨z,hz,hzy⟩ := exists_between (show max s (y-δ) < y from
    max_lt hx.1 (by linarith))
  have h₀ := (max_lt_iff.mp hz).1
  have h₁ := (max_lt_iff.mp hz).2
  refine ⟨z,⟨h₀.le,hzy⟩,fun x he => hd ⟨?_,⟨h₀.le.trans he.1,he.2.trans hx.2⟩⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [he.1,he.2]

theorem local_growth (hst : s ≤ t) (hH : ContinuousOn H (Icc s t))
    (hJ : ContinuousOn J₁ (Icc s t))
    (hl : ∀ ε > (0:ℝ), ∀ y ∈ Ioc s t, ∃ z ∈ Ico s y,
      |H y-H z| ≤ 2*ε*(J₁ y-J₁ z)) : H t = H s := by
  have hh (ε : ℝ) (he : 0 < ε) :
      |H t-H s| ≤ ε * (2*(J₁ t-J₁ s) + (t-s)) := by
    let G (x : ℝ) := |H x-H s| - ε*(2*J₁ x+x)
    have hc : ContinuousOn G (Icc s t) := (hH.sub continuousOn_const).abs.sub
      (continuousOn_const.mul ((continuousOn_const.mul hJ).add continuousOn_id))
    obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hc
    rcases hy.1.eq_or_lt with heq|hy'
    · subst y
      have ht : G t ≤ G s := hm (right_mem_Icc.mpr hst)
      simp only [G,sub_self,abs_zero] at ht
      linarith only [ht]
    obtain ⟨z,hz,hB⟩ := hl ε he y ⟨hy',hy.2⟩
    have hh : G z ≤ G y := hm ⟨hz.1,hz.2.le.trans hy.2⟩
    unfold G at hh
    exfalso
    linarith only [hh,hB,abs_sub_le (H y) (H z) (H s),mul_pos he (sub_pos.mpr hz.2)]
  have h₀ : Tendsto (fun ε : ℝ => ε * (2*(J₁ t-J₁ s) + (t-s))) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [zero_mul] using
      (show Continuous (fun ε : ℝ => ε * (2*(J₁ t-J₁ s) + (t-s))) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  have := ge_of_tendsto h₀ (eventually_mem_nhdsWithin.mono (fun ε hε => hh ε hε))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))

theorem primitive_integral (hi : IntervalIntegrable J₁ volume s t) (hst : s ≤ t) :
    Primitive (fun x => ∫ r in s..x, J₁ r) J₁ s t := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hst] at hc
  refine ⟨hst,hi,hc,fun a b ha hab hb => ?_⟩
  have h₁ := hi.mono_set (show uIcc s a ⊆ uIcc s t by
    rw [uIcc_of_le ha,uIcc_of_le hst]; exact Icc_subset_Icc_right (hab.trans hb))
  have h₂ := hi.mono_set (show uIcc a b ⊆ uIcc s t by
    rw [uIcc_of_le hab,uIcc_of_le hst]; exact Icc_subset_Icc ha hb)
  linarith only [intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

namespace Primitive

theorem restrict (h : Primitive H J₁ s t) (ha : s ≤ a) (hab : a ≤ c) (hc : c ≤ t) :
    Primitive H J₁ a c :=
  ⟨hab,h.integrable.mono_set (by
    rw [uIcc_of_le h.ordered,uIcc_of_le hab]
    exact Icc_subset_Icc ha hc),
    h.continuous.mono (Icc_subset_Icc ha hc),
    fun _ _ hx hxy hy => h.change _ _ (ha.trans hx) hxy (hy.trans hc)⟩

theorem integral (h : Primitive H J₁ s t) :
    H t - H s = ∫ x in s..t, J₁ x := h.change _ _ le_rfl h.ordered le_rfl

theorem derivative_control (h : Primitive H J₁ s t)
    (hd : ∀ r ∈ Icc s t, HasDerivAt Φ (Ψ (H r)) (H r))
    (hc : ContinuousOn (fun r => Ψ (H r)) (Icc s t)) (hε : 0 < ε) (hy : y ∈ Ioc s t) :
    ∃ z ∈ Ico s y, ∀ x ∈ Icc z y,
      |Φ (H x) - Φ (H y) - (H x - H y) * Ψ (H y)| ≤ ε * |H x-H y| ∧
      |Ψ (H x) - Ψ (H y)| ≤ ε := by
  have hy' := Ioc_subset_Icc_self hy
  have he := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hd _ hy')).def hε
  have hh : Tendsto (fun x => H x - H y) (𝓝[Icc s t] y) (𝓝 0) := by
    simpa only [sub_self] using (h.continuous y hy').tendsto.sub_const (H y)
  apply shrink_left hy
  filter_upwards [hh.eventually he,(hc y hy').tendsto.eventually
    (Metric.ball_mem_nhds (Ψ (H y)) hε)] with x hx hx'
  simp only [smul_eq_mul,Real.norm_eq_abs,add_sub_cancel] at hx
  rw [Real.dist_eq] at hx'
  exact ⟨hx,hx'.le⟩

theorem oscillation (hi : IntervalIntegrable J₁ volume s t)
    (hc : ContinuousOn U₁ (Icc s t)) (hst : s ≤ t)
    (he : ∀ r ∈ Icc s t, |U₁ r - U₁ t| ≤ ε) :
    |(∫ r in s..t, J₁ r * U₁ r) - (∫ r in s..t, J₁ r) * U₁ t| ≤
      ε * ∫ r in s..t, |J₁ r| := by
  have h₁ := hi.mul_continuousOn (by rw [uIcc_of_le hst]; exact hc)
  have h₂ := hi.mul_const (U₁ t)
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub h₁ h₂,
    ← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans
    (intervalIntegral.integral_mono_on hst (h₁.sub h₂).norm
      (hi.abs.const_mul _) (fun r hr => ?_))
  simp only [← mul_sub,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (he r hr) (abs_nonneg _)).trans_eq (mul_comm _ _)

end Primitive

namespace Primitive

theorem chain_equal (h : Primitive H J₁ s t)
    (hd : ∀ r ∈ Icc s t, HasDerivAt Φ (Ψ (H r)) (H r))
    (hc : ContinuousOn (fun r => Ψ (H r)) (Icc s t)) :
    Φ (H t) - Φ (H s) = ∫ r in s..t, J₁ r * Ψ (H r) := by
  let P (x) := ∫ r in s..x, J₁ r * Ψ (H r)
  let Q (x) := ∫ r in s..x, |J₁ r|
  have he : Primitive P (fun r => J₁ r * Ψ (H r)) s t :=
    primitive_integral (h.integrable.mul_continuousOn (by rw [uIcc_of_le h.ordered]; exact hc)) h.ordered
  have hf : Primitive Q (fun r => |J₁ r|) s t :=
    primitive_integral h.integrable.abs h.ordered
  have hh : ContinuousOn (fun r => Φ (H r)) (Icc s t) :=
    fun r hr => (hd r hr).continuousAt.comp_continuousWithinAt (h.continuous r hr)
  have hG : Φ (H t) - P t = Φ (H s) - P s := by
    refine local_growth h.ordered (hh.sub he.continuous) hf.continuous (fun ε hε y hy => ?_)
    obtain ⟨z,hz,h₀⟩ := h.derivative_control hd hc hε hy
    refine ⟨z,hz,?_⟩
    have h₁ := (h₀ z (left_mem_Icc.mpr hz.2.le)).1
    have h₂ := h.restrict hz.1 hz.2.le hy.2
    have h₃ : |H z-H y| ≤ Q y - Q z := by
      rw [abs_sub_comm,h₂.integral,hf.change z y hz.1 hz.2.le hy.2]
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := J₁) (μ := volume) hz.2.le)
    have h₄ := oscillation h₂.integrable (hc.mono (Icc_subset_Icc hz.1 hy.2))
      hz.2.le (fun x hx => (h₀ x hx).2)
    rw [← he.change z y hz.1 hz.2.le hy.2,← h₂.integral,
      ← hf.change z y hz.1 hz.2.le hy.2] at h₄
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₄).1,(abs_le.mp h₄).2,mul_le_mul_of_nonneg_left h₃ hε.le]
  simp only [P,intervalIntegral.integral_same] at hG
  linarith only [hG]

theorem chain (h : Primitive H J₁ s t)
    (hd : ∀ r ∈ Icc s t, HasDerivAt Φ (Ψ (H r)) (H r))
    (hc : ContinuousOn (fun r => Ψ (H r)) (Icc s t)) :
    Primitive (fun r => Φ (H r)) (fun r => J₁ r * Ψ (H r)) s t := by
  refine ⟨h.ordered,h.integrable.mul_continuousOn (by rw [uIcc_of_le h.ordered]; exact hc),
    (fun r hr => (hd r hr).continuousAt.comp_continuousWithinAt (h.continuous r hr)),?_⟩
  intro a b ha hab hb
  have he := Icc_subset_Icc ha hb
  exact (h.restrict ha hab hb).chain_equal (fun _ hr => hd _ (he hr)) (hc.mono he)

end Primitive

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
