import FengWangKac.BoltzmannHSUahPointwise

/-! # Exact second entropy balance for viscosity solutions -/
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

open Appendix.Regularized
variable {P₀ P₁ : Event → ℝ} {P₂ : Velocity → Prop} {seq : ℕ → Velocity → ℝ}

def mixedVariation (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  ∫ x, driftTerm b γ f x ∂(full b γ).law

def entropySecond (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  rowEnergy b γ f + mixedVariation b γ f

theorem duplicate_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {τ : α ≃ᵐ α} (hτ : MeasurePreserving τ μ μ) {P : α → ℝ} (hi : Integrable P μ) :
    Integrable (fun x => P x + P (τ x)) μ ∧
      (∫ x, P x + P (τ x) ∂μ) = 2 * ∫ x, P x ∂μ := by
  have hj : Integrable (fun x => P (τ x)) μ := hτ.integrable_comp_of_integrable hi
  exact ⟨hi.add hj,(integral_add hi hj).trans (by rw [hτ.integral_comp' P,two_mul])⟩

theorem symmetrize_integral (hi : Integrable P₀ W.law) :
    (∫ x, symmetrize P₀ x ∂W.law) = -(∫ x, P₀ x ∂W.law) := by
  obtain ⟨h₁,he⟩ := duplicate_integral W.exchange_preserving hi
  have hr := (duplicate_integral W.reverse_preserving h₁).2
  let P (x) := P₀ x + P₀ (exchange x)
  change (∫ x, -(1/4:ℝ) * (P x + P (reversal x)) ∂W.law) = _
  rw [integral_const_mul]
  exact (congrArg (fun y : ℝ => -(1/4:ℝ)*y) hr).trans (by rw [he]; ring)

theorem symmetrize_int {P : ℝ → Event → ℝ} {μ : Measure ℝ} [SFinite μ]
    (hi : Integrable (fun z : ℝ × Event => P z.1 z.2) (μ.prod W.law)) :
    Integrable (fun z : ℝ × Event => symmetrize (P z.1) z.2) (μ.prod W.law) := by
  haveI : SFinite W.law := rate_sfinite _
  have h₁ : Integrable (fun z : ℝ × Event => P z.1 (exchange z.2)) (μ.prod W.law) :=
    ((MeasurePreserving.id μ).prod W.exchange_preserving).integrable_comp_of_integrable hi
  have h₂ : Integrable (fun z : ℝ × Event => P z.1 (reversal z.2)) (μ.prod W.law) :=
    ((MeasurePreserving.id μ).prod W.reverse_preserving).integrable_comp_of_integrable hi
  have h₃ : Integrable (fun z : ℝ × Event => P z.1 (exchange (reversal z.2))) (μ.prod W.law) :=
    ((MeasurePreserving.id μ).prod W.reverse_preserving).integrable_comp_of_integrable h₁
  exact ((hi.add h₁).add (h₂.add h₃)).const_mul _

theorem physical_integral (H : S.Limit φ u) (ht : 0 ≤ t) :
    (∫ x, StrongLimit.physical (u t) x ∂(full b γ).law) = (production b γ (u t)).toReal := by
  rw [(StrongLimit.paired_integral H ht).2,StrongLimit.rate_eq H ht,neg_neg]

theorem integrated_change (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    (production b γ (u t)).toReal - (production b γ (u s)).toReal =
      ∫ z, symmetrize (rawTerm b γ (u z.1)) z.2
        ∂(volume.restrict (Ioc s t)).prod (full b γ).law := by
  haveI : SFinite (full b γ).law := rate_sfinite _
  have hp := symmetrize_int (P := fun r => rawTerm b γ (u r)) (raw_integrable H hs ht)
  rw [← physical_integral H (hs.trans ht),← physical_integral H hs,
    ← integral_sub (StrongLimit.paired_integral H (hs.trans ht)).1
      (StrongLimit.paired_integral H hs).1,integral_prod_symm _ hp]
  refine integral_congr_ae ?_
  filter_upwards [all_velocities (full b γ) (sections H hs ht)] with x hx
  exact pointwise_chain x hx.1.1 hx.1.2 hx.2.1 hx.2.2

theorem raw_integral (H : S.Limit φ u) (ht : 0 ≤ t)
    (hi : Integrable (rateChange (flux b γ (u t)) (u t)))
    (hk : ChargeBound (full b γ) (u t) R) :
    (∫ x, rawTerm b γ (u t) x ∂(full b γ).law) = entropySecond b γ (u t) := by
  have hf := (H.density t ht).measurable
  have hm := driver_meas hf (flux_meas b γ hf) hf
  have hd : Integrable (driftTerm b γ (u t)) (full b γ).law :=
    (integrable_norm_iff hm.aestronglyMeasurable).mp (drift_control H ht hi hk).integrable
  have hp := (integrable_norm_iff (product_meas b γ hf).aestronglyMeasurable).mp
    (product_control H ht hi).integrable
  simp only [rawTerm]
  rw [integral_add hd hp,product_integral H ht hi,add_comm]
  rfl

theorem raw_ae (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    ∀ᵐ r ∂volume.restrict (Ioc s t),
      (∫ x, rawTerm b γ (u r) x ∂(full b γ).law) = entropySecond b γ (u r) := by
  obtain ⟨R,_,hk⟩ := limit_charge S (hs.trans ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(score_interval H hs ht).prod_right_ae]
    with r hr hi
  exact raw_integral H (hs.trans hr.1.le) hi (hk H _ ⟨hs.trans hr.1.le,hr.2⟩)

theorem second_integrable (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    IntegrableOn (fun r => entropySecond b γ (u r)) (Ioc s t) := by
  haveI : SFinite (full b γ).law := rate_sfinite _
  exact (raw_integrable H hs ht).integral_prod_left.congr (raw_ae H hs ht)

/-- The derivative of the Boltzmann H-functional has this integral increment
on every compact time interval, including across all singular times. -/
theorem second_balance (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    (production b γ (u s)).toReal - (production b γ (u t)).toReal =
      ∫ r in Ioc s t, entropySecond b γ (u r) := by
  haveI : SFinite (full b γ).law := rate_sfinite _
  have hi := raw_integrable H hs ht
  have hp := symmetrize_int (P := fun r => rawTerm b γ (u r)) hi
  rw [← neg_sub,integrated_change H hs ht,integral_prod _ hp,← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae,raw_ae H hs ht] with r hr he
  rw [symmetrize_integral hr,neg_neg]
  exact he

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
