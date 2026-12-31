import FengWangKac.BoltzmannHSUuProduction

/-! # Entropy tangents integrated against the mild equation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
open Appendix.Regularized

theorem nested_log (W : Rate) (f g : Velocity → ℝ) (v : Velocity) :
    nested W (logarithmic f g) v = entropySlope f v * nested W (difference g) v :=
  nested_test W (difference g) (entropySlope f) v

theorem tested_integral (h : S.Limit φ u) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Integrable (fun v => entropySlope (u a) v * flux b γ (u t) v) ∧
      (∫ v, entropySlope (u a) v * flux b γ (u t) v) = rate b γ (u a) (u t) := by
  have hi := logarithmic_int h ha ht
  have he := nested_int hi
  have hh := integral_nested hi
  have hq : nested (full b γ) (logarithmic (u a) (u t)) =
      fun v => entropySlope (u a) v * flux b γ (u t) v := funext (nested_log _ _ _)
  rw [hq] at he hh
  exact ⟨he,hh⟩

theorem tested_spacetime (h : S.Limit φ u) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    Integrable (fun z : ℝ × Velocity => entropySlope (u a) z.2 * flux b γ (u z.1) z.2)
      ((volume.restrict (Ioc s t)).prod volume) := by
  have hm := ((((h.density a ha).measurable.log.add (measurable_const (a := (1:ℝ)))).comp
    (measurable_snd (α := ℝ))).mul (flux_joint b γ h.joint))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (tested_integral h ha (hs.trans hr.1.le)).1
  obtain ⟨K,hk⟩ := controls h
  obtain ⟨c,hc,A,_,hl⟩ := h.fisher_solution.floor a ha
  have hi : IntegrableOn (fun _ => allowance c A 1*K + 1*(K+K)) (Ioc s t) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hi.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hh := nested_l1 (logarithmic_int h ha (hs.trans hr.1.le))
  simp only [nested_log] at hh
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine hh.trans ?_
  simp only [Real.norm_eq_abs]
  exact (fixed_bound h hk ha (hs.trans hr.1.le) hc (hl a ⟨ha,le_rfl⟩) zero_lt_one).le

theorem slope_increment (h : S.Limit φ u) (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : s ≤ t) :
    Integrable (fun v => entropySlope (u a) v * (u t v - u s v)) ∧
    (∫ v, entropySlope (u a) v * (u t v - u s v)) =
      ∫ r in Ioc s t, rate b γ (u a) (u r) := by
  have hi := tested_spacetime (t := t) h ha hs
  have he : (fun v => ∫ r in Ioc s t, entropySlope (u a) v * flux b γ (u r) v)
      =ᵐ[volume] fun v => entropySlope (u a) v * (u t v - u s v) := by
    filter_upwards [mild_sub h hs ht] with v hv
    rw [hv,integral_const_mul]
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  rw [← integral_congr_ae he,← integral_prod_symm _ hi,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (tested_integral h ha (hs.trans hr.1.le)).2

theorem tangent (hx : 0 < x) (hy : 0 < y) :
    (log x + 1) * (y-x) ≤ log y * y - log x * x := by
  have hh := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hh
  have he := mul_le_mul_of_nonneg_right hh hy.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hy.ne'] at he
  linarith only [he]

theorem squeeze_entropy (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ r in Ioc s t, rate b γ (u s) (u r)) ≤
      boltzmannEntropy (u t) - boltzmannEntropy (u s) ∧
    boltzmannEntropy (u t) - boltzmannEntropy (u s) ≤
      ∫ r in Ioc s t, rate b γ (u t) (u r) := by
  have h₁ := slope_increment h hs hs ht
  have h₂ := slope_increment h (hs.trans ht) hs ht
  have ht' := hs.trans ht
  have ha := h.dissipative.entropy s hs
  have hb := h.dissipative.entropy t ht'
  rw [← h₁.2,← h₂.2,boltzmannEntropy,boltzmannEntropy,← integral_sub hb ha]
  refine ⟨integral_mono_ae h₁.1 (hb.sub ha) ?_,integral_mono_ae (hb.sub ha) h₂.1 ?_⟩
  · filter_upwards [positive h hs,positive h ht'] with v hv hw
    exact tangent hv hw
  · filter_upwards [positive h hs,positive h ht'] with v hv hw
    simp only [entropySlope]
    linarith only [tangent hw hv]

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
