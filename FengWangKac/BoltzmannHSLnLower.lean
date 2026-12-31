import FengWangKac.BoltzmannHSLnProduction

/-! # Lower semicontinuity of entropy production for varying collision kernels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



theorem coefficient_lower {U X Y : ℕ → ℝ}
    (hu : Tendsto U atTop (𝓝 x)) (hx : Tendsto X atTop (𝓝 y))
    (hy : Tendsto Y atTop (𝓝 z)) (h : 0 ≤ y) (h' : 0 ≤ z) :
    ENNReal.ofReal x * change y z ≤
      liminf (fun n => ENNReal.ofReal (U n) * change (X n) (Y n)) atTop := by
  rw [change,ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  have hj := (fraction_range j).1
  have hm : Tendsto (fun n => smoothChange (fraction j) (X n) (Y n)) atTop
      (𝓝 (smoothChange (fraction j) y z)) :=
    ((hx.sub hy).const_mul _).mul (((hx.add_const _).log (by positivity)).sub
      ((hy.add_const _).log (by positivity)))
  have hn := ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.tendsto _).comp hu)
    (Or.inr ENNReal.ofReal_ne_top) ((ENNReal.continuous_ofReal.tendsto _).comp hm)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [← hn.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    mul_le_mul' (le_refl _) (le_iSup (fun j => ENNReal.ofReal (smoothChange (fraction j)
      (X n) (Y n))) j))

theorem production_lower {laws : ℕ → Angular} {gammas : ℕ → ℝ}
    (hf : Density f) (hm : ∀ n, Measurable (seq n))
    (hc : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v) atTop (𝓝 (f v)))
    (hK : ∀ x : Event, Tendsto (fun n => full (laws n) (gammas n) x) atTop
      (𝓝 (full b γ x))) :
    production b γ f ≤ liminf (fun n => production (laws n) (gammas n) (seq n)) atTop := by
  have hp : ∀ᵐ p ∂volume, Tendsto (fun n => product (seq n) (seq n) p) atTop
      (𝓝 (product f f p)) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae hc] with p h₁ h₂
    exact h₁.mul h₂
  have hx : ∀ᵐ e ∂events, Tendsto (fun n => product (seq n) (seq n) (before e))
      atTop (𝓝 (product f f (before e))) := Measure.quasiMeasurePreserving_fst.ae hp
  simp_rw [production_events b γ hf.measurable,
    fun n => production_events (laws n) (gammas n) (hm n)]
  refine le_trans ?_ (lintegral_liminf_le (fun n =>
    (full (laws n) (gammas n)).measurable.ennreal_ofReal.mul (charge_meas (hm n))))
  apply lintegral_mono_ae
  filter_upwards [hx,reversal_preserving.quasiMeasurePreserving.ae hx] with x h₁ h₂
  simp only [before_reverse] at h₂
  exact coefficient_lower (hK x) h₂ h₁ (hf.pair_nonneg _) (hf.pair_nonneg _)

namespace Scheme

theorem full_limit (S : Scheme b γ f) (x : Event) :
    Tendsto (fun n => full (S.law n) (exponent γ n) x) atTop (𝓝 (full b γ x)) := by
  rcases x with ⟨p,σ⟩
  by_cases hp : speed p = 0
  · simp [full,isotropic,hp]
  simp_rw [full_eq hp,fun n => S.adds n (cosine p σ)]
  have ha := (S.small.mul_const (S.extra (cosine p σ))).const_add (b (cosine p σ))
  rw [zero_mul,add_zero] at ha
  exact ((Real.continuousAt_const_rpow hp).tendsto.comp (exponent_limit γ)).mul ha

theorem Limit.production_lower {S : Scheme b γ f} (h : S.Limit φ u) (ht : 0 ≤ t) :
    production b γ (u t) ≤ liminf (fun n =>
      production (S.law (φ n)) (exponent γ (φ n)) (S.path (φ n) t)) atTop :=
  Viscosity.production_lower (h.density t ht) (fun n => (S.densities (φ n) ht).measurable)
    (h.pointwise t ht) (fun x => (S.full_limit x).comp h.strict.tendsto_atTop)

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
