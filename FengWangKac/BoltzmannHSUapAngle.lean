import FengWangKac.BoltzmannHSUaoJoint
import FengWangKac.BoltzmannHSUxGap

/-! # A uniform angular tail estimate for one-sided charges -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

def removed (R c : ℝ) := if cos R < c then (1:ℝ) else 0

theorem removed_range (R c : ℝ) : removed R c ∈ Icc (0:ℝ) 1 := by
  unfold removed
  split <;> simp

theorem removed_meas (R : ℝ) : Measurable (removed R) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

def grazing (R : ℝ) (e : Event) := removed R (cosine e.1 e.2)

theorem grazing_meas (R : ℝ) : Measurable (grazing R) :=
  (removed_meas R).comp measurable_cosine

theorem grazing_sample (R s : ℝ) (v : Velocity) (hX : 0 < X.1) :
    grazing R (eventAt v s X) = removed R (cos s) := by
  have hc : cosine (v,(draw v s X).1) (draw v s X).2 = cos s := by
    rw [cosine,draw_partner,Decay.incoming_partner v hX]
    exact scatter_cosine s X.2
  simp only [grazing,eventAt,Decay.fixFirst,hc]

def grazingMoment (b : Angular) (R : ℝ) :=
  ∫ s, removed R (cos s)*s ∂angleMeasure b

theorem grazing_int (hb : FirstMoment b) (R : ℝ) :
    Integrable (fun s => removed R (cos s)*s) (angleMeasure b) := by
  refine hb.first.norm.mono' (((removed_meas _).comp continuous_cos.measurable).mul
    measurable_id).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [norm_mul,Real.norm_of_nonneg (removed_range R (cos s)).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (removed_range _ _).2

theorem grazingMoment_nn (hb : FirstMoment b) (R : ℝ) : 0 ≤ grazingMoment b R :=
  integral_nonneg_of_ae ((angleMeasure_range hb.folded).mono fun _ hs =>
    mul_nonneg (removed_range _ _).1 hs.1.le)

theorem grazingMoment_zero (hb : FirstMoment b) :
    Tendsto (fun n => grazingMoment b (fraction n)) atTop (𝓝 0) := by
  have hh (n) := grazing_int hb (fraction n)
  have ht : ∀ᵐ s ∂angleMeasure b,
      Tendsto (fun n => removed (fraction n) (cos s)*s) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [angleMeasure_range hb.folded] with s hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [fraction_limit.eventually (gt_mem_nhds hs.1)] with n hn
    have he : cos s ≤ cos (fraction n) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (fraction_range n).1.le
        (by linarith [hs.2,Real.pi_pos]) hn.le
    rw [removed,if_neg (not_lt_of_ge he),zero_mul]
  have h₀ (n) : ∀ᵐ s ∂angleMeasure b, ‖removed (fraction n) (cos s)*s‖ ≤ ‖s‖ := by
    filter_upwards with s
    rw [norm_mul,Real.norm_of_nonneg (removed_range _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (removed_range _ _).2
  simpa only [grazingMoment,integral_zero] using tendsto_integral_of_dominated_convergence _
    (fun n => (hh n).aestronglyMeasurable) hb.first.norm h₀ ht

theorem grazing_control (hb : FirstMoment b) (hm : Measurable E)
    (hn : ∀ e, 0 ≤ E e) (hK : 0 ≤ K) (R : ℝ)
    (h : ∀ s, FoldAngle s → Expected ((spinLaw γ).prod volume)
      (fun z => E (eventAt z.2 s z.1)) (K*s)) :
    Expected (full b γ).law (fun e => grazing R e * E e) (K*grazingMoment b R) := by
  have hu := (grazing_meas R).mul hm
  have hv (e : Event) : 0 ≤ grazing R e * E e :=
    mul_nonneg (removed_range _ _).1 (hn _)
  refine expected_extended hu hv (mul_nonneg hK (grazingMoment_nn hb _)) ?_
  have hq : 0 ≤ᵐ[angleMeasure b] fun s => K*(removed R (cos s)*s) :=
    (angleMeasure_range hb.folded).mono fun _ hs =>
      mul_nonneg hK (mul_nonneg (removed_range _ _).1 hs.1.le)
  rw [law_spin _ _ hu.ennreal_ofReal,grazingMoment,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((grazing_int hb R).const_mul _) hq]
  apply lintegral_mono_ae
  filter_upwards [angleMeasure_range hb.folded] with s hs
  have hx := (h s hs).scale (removed_range R (cos s)).1
  rw [mul_left_comm] at hx
  refine le_trans ?_ (extended_expected
    (fun z => mul_nonneg (removed_range R (cos s)).1 (hn _)) hx)
  apply lintegral_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  rw [grazing_sample _ _ _ hz]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
