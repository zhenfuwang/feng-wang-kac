import FengWangKac.BoltzmannPowerWeightPotential

/-! # Cutoff removal in polynomial Fisher production -/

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

theorem test_limit {kernels : ℕ → Angular}
    (hr : RateLimit b γ (fun n => full (kernels n) γ))
    (ht : (GrowthTest j₀) ψ K) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hc : ∀ n, (kernels n).Cutoff) (hγ : VerySoft γ) :
    Tendsto (fun n => ∫ v, ψ v * Q (full (kernels n) γ) f f v) atTop
      (𝓝 (∫ v, ψ v * softQ b γ f v)) := by
  simp_rw [← softQ_cutoff (hc _) hf.density hf.continuous]
  have hi := (envelope_bell j₀) (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  have hm := hf.continuous.measurable
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (ht.measurable.mul ((measurable_angularProjection hm _).mul hm)).aestronglyMeasurable)
    (hi.const_mul K) (fun n => ae_of_all _ fun v =>
      ht.majorant (flux_majorant hf hb hγ (hr.below n) v)) (ae_of_all _ fun v => ?_)
  have hh := hr.soft hb hγ (seq := fun _ => f) (fun _ => hf) (fun _ => tendsto_const_nhds) v
  simp_rw [Decay.collision_self _ _ hf.density] at hh
  exact hh.const_mul _

variable {j₀} in
theorem WorkBound.production (hw : (WorkBound j₀) b γ ν₀ K m) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    (∫ v, (test j₀) f v * softQ b γ f v) ≤ (charge j₀) K m f := by
  have he := fun n => (stepSize_range zero_lt_one n).1
  have hr := tilt_limit b (π/2) γ hb.exponent.1 he (stepSize_limit 1)
  have hc := fun n => hb.tilted_cutoff (he n)
  have ht := (test_limit j₀) hr ((test_bound j₀) hf) hf.slice hb.folded hc hγ
  by_contra! h
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr h)
  have hl : (∫ v, (test j₀) f v * softQ b γ f v) ≤ (charge j₀) K m f + ε := by
    apply le_of_tendsto ht
    filter_upwards [hw hf hb.exponent.1 ε hε] with n hn
    rw [(test_cutoff j₀) hf (tilt_folded hb.folded hb.exponent.1 (he n) _) (hc n) hγ]
    exact hn
  linarith only [hl,hε']

def residual (b : Angular) (γ : ℝ) (f g : Velocity → ℝ) (r : ℝ) :=
  ∫ v, (envelope j₀) v * |error b γ f g r v|

theorem residual_bound (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (r : ℝ) (v : Velocity) :
    ‖(envelope j₀) v * |error b γ f g r v|‖ ≤
      2*|r| * ((envelope j₀) v * bell C a v) +
        (envelope j₀) v * bell (fluxConstant L C a b) (a/2/2) v := by
  unfold envelope
  rw [mul_assoc _ _ |error b γ f g r v|,norm_mul,Real.norm_of_nonneg ((weight_pos j₀) v).le]
  exact (mul_le_mul_of_nonneg_left (error_bound hf hg hb hγ r v) ((weight_pos j₀) v).le).trans_eq
    (by ring)

theorem residual_int (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (r : ℝ) :
    Integrable (fun v => (envelope j₀) v * |error b γ f g r v|) := by
  have ha := hf.bounds.decay
  have hi := (((envelope_bell j₀) ha C).const_mul (2*|r|)).add''
    ((envelope_bell j₀) (half_pos (half_pos ha)) (fluxConstant L C a b))
  refine hi.mono' ?_ (ae_of_all _ ((residual_bound j₀) hf hg hb hγ r))
  simp only [envelope,mul_assoc]
  exact (weight_continuous j₀).aestronglyMeasurable.mul (error_int hf hg hb hγ r).aestronglyMeasurable

theorem integral_test (h : (GrowthTest j₀) ψ K) (hf : LogSlice f c C a A L) :
    Integrable (fun v => ψ v * f v) :=
  h.integrable hf.continuous.measurable hf.bounds.decay (fun v =>
    (Real.norm_of_nonneg (hf.density.pos v).le).trans_le (hf.bounds.upper v))

theorem residual_test (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : (GrowthTest j₀) ψ K) (r : ℝ) :
    r * ((∫ v, ψ v*f v)-(∫ v, ψ v*g v)) - (∫ v, ψ v * softQ b γ f v) ≤
      K * (residual j₀) b γ f g r := by
  have hs := ht.integrable (source_measurable hf b γ)
    (half_pos (half_pos hf.bounds.decay)) (soft_majorant hf hb hγ)
  have ha := (integral_test j₀) ht hf
  have hd := (integral_test j₀) ht hg
  rw [← integral_sub ha hd,← integral_const_mul,← integral_sub ((ha.sub' hd).const_mul r) hs,
    residual,← integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((residual_int j₀) hf hg hb hγ r).const_mul K)
    (ae_of_all _ fun v => ?_)
  rw [← mul_sub,mul_left_comm r,← mul_sub,norm_mul,Real.norm_eq_abs (r*_ - _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht.bound v) (abs_nonneg _)

variable {j₀} in
theorem WorkBound.tangent (hw : (WorkBound j₀) b γ ν₀ K m) (hf : LogSlice f c C a A L)
    (hg : LogSlice g c C a A L) (h₁ : ContDiff ℝ 2 f) (h₂ : ContDiff ℝ 2 g)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hr : 0 ≤ r) :
    r * ((info j₀) f - (info j₀) g) ≤ (charge j₀) K m f + (scale j₀) L * (residual j₀) b γ f g r := by
  have h := to_datum hf h₁
  have ht := (residual_test j₀) hf hg hb.folded hγ ((test_bound j₀) h) r
  rw [(contact j₀) h] at ht
  have hs := mul_le_mul_of_nonneg_left (sub_le_sub_left ((support j₀) h (to_datum hg h₂)) ((info j₀) f)) hr
  linarith only [ht,hs,hw.production h hb hγ]

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
