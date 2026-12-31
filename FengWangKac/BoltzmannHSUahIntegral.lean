import FengWangKac.BoltzmannHSUahProjection

/-! # Absolute spacetime integrability of the differentiated collision costs -/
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

def rawTerm (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  driftTerm b γ f x + productTerm b γ f x

theorem raw_meas_aux {Q : ℝ → Velocity → ℝ} (hu : Measurable (Function.uncurry u))
    (hq : Measurable (Function.uncurry Q)) :
    Measurable (fun z : ℝ × Event => driver (u z.1) (Q z.1) (u z.1) z.2 +
      (Q z.1 (before z.2).1 / u z.1 (before z.2).1) * difference (u z.1) z.2) := by
  have h₁ (P : Event → Velocity) (hm : Measurable P) :
      Measurable (fun z : ℝ × Event => u z.1 (P z.2)) :=
    hu.comp (measurable_fst.prodMk (hm.comp measurable_snd))
  have hp : Measurable after := by
    rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
    exact measurable_fst.comp reversal.measurable
  have hv := h₁ (fun x => (before x).1) measurable_fst.fst
  have hw := h₁ (fun x => (before x).2) measurable_fst.snd
  have hq' : Measurable (fun z : ℝ × Event => Q z.1 (before z.2).1) :=
    hq.comp (measurable_fst.prodMk measurable_snd.fst.fst)
  have hj : Measurable (fun z : ℝ × Event => jumpAt (logDensity (u z.1)) z.2) :=
    (((h₁ (fun x => (after x).1) hp.fst).log).add
      (h₁ (fun x => (after x).2) hp.snd).log).sub (hv.log.add hw.log)
  exact ((hq'.mul hw).mul hj).add ((hq'.div hv).mul (difference_joint hu))

theorem raw_meas (b : Angular) (γ : ℝ) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Event => rawTerm b γ (u z.1) z.2) :=
  raw_meas_aux (Q := fun t => flux b γ (u t)) hu (flux_joint b γ hu)

theorem rate_sfinite (W : Rate) : SFinite W.law := by
  change SFinite W.pair.law
  infer_instance

theorem combined_price (hR : 0 < R) (he : 0 ≤ E) :
    √(1+E)*R + projectionCost L E ≤ (R+1+4*|L|)*(1+E) := by
  have hp : √(1+E) ≤ 1+E :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  unfold projectionCost
  linarith only [he,mul_le_mul_of_nonneg_right hp hR.le,
    mul_le_mul_of_nonneg_right hp (abs_nonneg L),
    mul_le_mul_of_nonneg_left (le_abs_self L) (Real.sqrt_nonneg (1+E))]

theorem raw_expected (H : S.Limit φ u) (ht : 0 ≤ t)
    (hi : Integrable (rateChange (flux b γ (u t)) (u t)))
    (hk : ChargeBound (full b γ) (u t) R) (hR : 0 < R) :
    Expected (full b γ).law (fun x => |rawTerm b γ (u t) x|)
      ((R+1+4*|budget b γ f|)*(1+rowEnergy b γ (u t))) := by
  have hm := (H.density t ht).measurable
  have hd := driver_meas hm (flux_meas b γ hm) hm
  have hh := (drift_control H ht hi hk).add (product_control H ht hi)
  exact (hh.trans (combined_price hR (rowEnergy_nonneg (H.density t ht) _ _))).mono
    (hd.add (product_meas _ _ hm)).abs (fun _ => abs_nonneg _) (fun _ => abs_add_le _ _)

theorem row_integrable (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    IntegrableOn (fun r => rowEnergy b γ (u r)) (Ioc s t) :=
  (score_interval H hs ht).integral_prod_left

theorem raw_integrable (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    Integrable (fun z : ℝ × Event => rawTerm b γ (u z.1) z.2)
      ((volume.restrict (Ioc s t)).prod (full b γ).law) := by
  haveI : SFinite (full b γ).law := rate_sfinite _
  obtain ⟨R,hR,h⟩ := limit_charge S (hs.trans ht)
  let K := R+1+4*|budget b γ f|
  let M (r : ℝ) := K*(1+rowEnergy b γ (u r))
  have hi : IntegrableOn M (Ioc s t) :=
    ((integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).add
      (row_integrable H hs ht)).const_mul K
  have he : Expected (volume.restrict (Ioc s t)) M (∫ r in Ioc s t, M r) := ⟨hi,le_rfl⟩
  refine (integrable_norm_iff (raw_meas b γ H.joint).aestronglyMeasurable).mp ?_
  refine (Temporal.joint (ν := (full b γ).law) (raw_meas b γ H.joint).abs
    (fun _ => abs_nonneg _) he ?_).integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(score_interval H hs ht).prod_right_ae]
    with r hr hr'
  have hr₀ := hs.trans hr.1.le
  exact raw_expected H hr₀ hr' (h H r ⟨hr₀,hr.2⟩) hR

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
