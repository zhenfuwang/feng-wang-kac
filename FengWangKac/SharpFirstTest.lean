import FengWangKac.SharpFirstFrozen
import FengWangKac.SharpFirstAdditive

/-! # The frozen weak law of a single velocity coordinate -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {A : ℝ → Configuration n → Configuration n}
  {T G H t : ℝ} {ψ : Velocity → ℝ} {g : ℝ → Velocity → ℝ}

def weakRate (P : Configuration n → ℝ) (A : Configuration n → Configuration n)
    (ψ : Velocity → ℝ) := signedRate P A (weight ψ) / n

theorem weight_reg (hs : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ 1 (logGradient (weight ψ)) := by
  rw [weight_gradient]
  exact (Bernstein.smooth_gradient hs).of_le (by simp)

theorem ScoreLaw.test (h : ScoreLaw P A T) (ht : t ∈ Icc 0 T)
    (he : ∀ t, 0 ≤ t → ExchangeableDensity (P t))
    (hg : ∀ t, 0 ≤ t → g t =ᵐ[volume] oneVelocity h.count (P t))
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (hb : FluxBounds (weight ψ) G H) :
    IntervalIntegrable (fun s => weakRate (P s) (A s) ψ) volume 0 t ∧
    (∫ s in (0:ℝ)..t, weakRate (P s) (A s) ψ) =
      (∫ v, ψ v * g t v) - ∫ v, ψ v * g 0 v := by
  obtain ⟨hi,hr⟩ := h.frozen ht (weight_pos ψ) (weight_reg hs) hb
    (log_weight_smooth hs n) (fun _ hu => log_weight_integrable
      (h.weak.integrable hu) hs.continuous hk)
  have hw (s) (hu : 0 ≤ s) := additive h.count (h.weak.integrable hu) (he s hu)
    (hg s hu) hs.continuous hk
  refine ⟨hi.div_const _,?_⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.count
  unfold weakRate
  rw [intervalIntegral.integral_div,hr,hw t ht.1,hw 0 le_rfl,← mul_sub,mul_div_cancel_left₀ _
    hn.ne']

theorem ScoreLaw.increment (h : ScoreLaw P A T) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (he : ∀ t, 0 ≤ t → ExchangeableDensity (P t))
    (hg : ∀ t, 0 ≤ t → g t =ᵐ[volume] oneVelocity h.count (P t))
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (hf : FluxBounds (weight ψ) G H) :
    IntegrableOn (fun s => weakRate (P s) (A s) ψ) (Ioc a b) ∧
    (∫ s in Ioc a b, weakRate (P s) (A s) ψ) =
      (∫ v, ψ v * g b v) - ∫ v, ψ v * g a v := by
  obtain ⟨hi,hu⟩ := h.test (t := a) ⟨ha,hab.trans hb⟩ he hg hs hk hf
  obtain ⟨hj,hv⟩ := h.test (t := b) ⟨ha.trans hab,hb⟩ he hg hs hk hf
  have hx := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).mp hj).mono_set
    (Ioc_subset_Ioc_left (b := b) ha)
  refine ⟨hx,?_⟩
  have hw := intervalIntegral.integral_add_adjacent_intervals hi
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hx)
  rw [hu,hv,intervalIntegral.integral_of_le hab] at hw
  linarith only [hw]

end FengWangKac.Sharp.First
