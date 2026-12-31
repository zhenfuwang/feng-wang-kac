import FengWangKac.BoltzmannHSUaeScheme
import FengWangKac.BoltzmannHSLnLower

/-! # Uniform control of the collision variation for any soft comparison exponent -/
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



open StrongLimit
variable {b' : Angular} {se : ℕ → Velocity → ℝ} {W₁ W₂ : Rate}

/-- A density with enough regularity to integrate every collision increment
and compare it to a second density, without assuming either is a solution. -/
structure VariationControl (f : Velocity → ℝ) (γ B I : ℝ) : Prop where
  density : Density f
  cubic : Expected volume (fun v => f v^3) B
  orbit : ∀ s, Expected ((spinLaw γ).prod volume) (fun z => |orbitChange s f z|)
    (2 * Temporal.cost γ B I * |s|)

theorem path_control (S : Scheme b γ f) (ht : 0 ≤ t) (hκ : VerySoft κ) (n : ℕ) :
    VariationControl (S.path n t) κ (cubicCap f) (information f) := by
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice n ht
  refine ⟨⟨hf.continuous.measurable,fun v => (hf.density.pos v).le,
    hf.density.integrable,hf.density.mass⟩,S.cubic n ht,fun s => ?_⟩
  rw [two_mul]
  simp_rw [orbitChange_eq]
  exact Temporal.variation hf hκ (S.cubic n ht) (S.information n ht) s

theorem limit_control (H : S.Limit φ u) (ht : 0 ≤ t) (hκ : VerySoft κ) :
    VariationControl (u t) κ (cubicCap f) (information f) := by
  refine ⟨H.density t ht,H.cubic ht,fun s => ?_⟩
  have hv := ((H.varying ht).orbital κ s).abs_test (measurable_const (a := (1:ℝ)))
  simp only [mul_one] at hv
  exact hv.expect (fun _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
    (fun n => (path_control S ht hκ (φ n)).orbit s)

theorem VariationControl.integrable (hf : VariationControl f γ B I) (hb : FirstMoment b) :
    Integrable (difference f) (full b γ).law := by
  have hh := orbit_expected hb γ hf.density.measurable
    (measurable_const (a := (1:ℝ))) (fun _ => zero_le_one)
    (K := 2*Temporal.cost γ B I) (fun s _ => by simpa only [mul_one] using hf.orbit s)
  simp only [mul_one] at hh
  exact (integrable_norm_iff (difference_meas hf.density.measurable).aestronglyMeasurable).mp
    hh.integrable

theorem total_le (hf : VariationControl f γ B I) (hg : VariationControl g γ B I)
    (hγ : VerySoft γ) (s : ℝ) :
    ‖total γ s f g‖ ≤ 4 * Temporal.cost γ B I * |s| := by
  rw [Real.norm_of_nonneg (total_nn _ _ _ _)]
  have hh := (hf.orbit s).add (hg.orbit s)
  have hi := deviation_expected hγ hf.density hg.density hf.cubic hg.cubic zero_lt_one s
  exact (integral_mono hi.integrable hh.integrable (fun _ => abs_sub _ _)).trans
    (hh.le.trans_eq (by ring))

theorem gap_formula (hf : VariationControl f γ B I) (hg : VariationControl g γ B I)
    (hγ : VerySoft γ) (hb : FirstMoment b) :
    StrongLimit.gap b γ f g = ∫ s, total γ s f g ∂angleMeasure b := by
  have ht := hf.density.measurable
  have hr := hg.density.measurable
  have hi : Integrable (fun s => total γ s f g) (angleMeasure b) :=
    (hb.first.abs.const_mul _).mono' (total_meas γ ht hr).aestronglyMeasurable
      (ae_of_all _ (total_le hf hg hγ))
  have he := ((hf.integrable hb).sub (hg.integrable hb)).abs
  simp only [Pi.sub_apply] at he
  have hm := ((difference_meas ht).sub (difference_meas hr)).abs
  apply (ENNReal.ofReal_eq_ofReal_iff (StrongLimit.gap_nn _ _ _ _) (integral_nonneg
    (fun _ => total_nn _ _ _ _))).mp
  rw [StrongLimit.gap,ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun _ => abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => total_nn _ _ _ _),
    law_spin _ _ hm.ennreal_ofReal]
  refine lintegral_congr (fun s => ?_)
  have ha := deviation_expected hγ hf.density hg.density hf.cubic hg.cubic zero_lt_one s
  rw [total,ofReal_integral_eq_lintegral_ofReal ha.integrable
    (ae_of_all _ fun _ => abs_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  simp only [deviation,difference_eq _ _ _ hz,orbitChange_eq]

theorem total_converges (hf : VariationControl f γ B I)
    (hn : ∀ n, VariationControl (se n) γ B I) (hγ : VerySoft γ)
    (hc : Tendsto (fun n => velocityL1 (se n) f) atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun n => total γ s (se n) f) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall
    (fun _ => ha.trans_le (total_nn _ _ _ _)),fun ε hε => ?_⟩
  have he : Tendsto (fun δ : ℝ => 4 * StrongLimit.bound γ B δ 0)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simp only [StrongLimit.bound,mul_zero,add_zero]
    simpa only [zero_mul,add_zero,mul_zero] using
      (show Continuous (fun δ : ℝ =>
        4 * (δ * (StrongLimit.mass γ * B) + δ * (StrongLimit.mass γ * (B+B))))
        by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨δ,hδ,hδε⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0)).and
    (he.eventually (gt_mem_nhds hε))).exists
  have hh : Continuous (fun x => 4 * StrongLimit.bound γ B δ x) := by
    unfold StrongLimit.bound; fun_prop
  filter_upwards [((hh.tendsto 0).comp hc).eventually (gt_mem_nhds hδε)] with n hn'
  exact (deviation_expected hγ (hn n).density hf.density (hn n).cubic
    hf.cubic hδ s).le.trans_lt hn'

theorem gap_converges (hf : VariationControl f γ B I)
    (hn : ∀ n, VariationControl (se n) γ B I) (hγ : VerySoft γ) (hb : FirstMoment b)
    (hc : Tendsto (fun n => velocityL1 (se n) f) atTop (𝓝 0)) :
    Tendsto (fun n => StrongLimit.gap b γ (se n) f) atTop (𝓝 0) := by
  simp_rw [fun n => gap_formula (hn n) hf hγ hb]
  conv_rhs => rw [← integral_zero (α := ℝ) (μ := angleMeasure b) (G := ℝ)]
  exact tendsto_integral_of_dominated_convergence _
    (fun n => (total_meas γ (hn n).density.measurable hf.density.measurable).aestronglyMeasurable)
    (hb.first.abs.const_mul _) (fun n => ae_of_all _ (total_le (hn n) hf hγ))
      (ae_of_all _ (total_converges hf hn hγ hc))

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
