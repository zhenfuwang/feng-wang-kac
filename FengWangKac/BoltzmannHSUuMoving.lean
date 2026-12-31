import FengWangKac.BoltzmannHSUuControl

/-! # Controlling moving logarithmic tests by a local L¹ distance -/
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
def logarithmic (f g : Velocity → ℝ) (x : Event) :=
  entropySlope f (before x).1 * difference g x

def rate (b : Angular) (γ : ℝ) (f g : Velocity → ℝ) :=
  ∫ x, logarithmic f g x ∂(full b γ).law

theorem logarithmic_meas (hf : Measurable f) (hg : Measurable g) :
    Measurable (logarithmic f g) :=
  (((hf.comp measurable_fst.fst).log.add measurable_const).mul (difference_meas hg))

def surplus (δ : ℝ) (f g : Velocity → ℝ) (v : Velocity) :=
  δ⁻¹ * excess δ v (f v) (g v)

theorem surplus_admissible (hf : Density f) (hg : Density g) (hc : 0 < c)
    (hf' : ∀ᵐ v ∂volume, bell c A v ≤ f v) (hg' : ∀ᵐ v ∂volume, bell c A v ≤ g v)
    (hδ : 0 < δ) (hd : δ⁻¹ ^ 3 * (penalty c A δ * velocityL1 f g) ≤ 1) :
    Dual.Admissible (surplus δ f g) := by
  have hm : Measurable (surplus δ f g) := measurable_const.mul (((hf.measurable.log.sub
    hg.measurable.log).abs.sub (measurable_const.mul quartic_meas)).max measurable_const)
  have hn (v) : 0 ≤ surplus δ f g v :=
    mul_nonneg (inv_nonneg.mpr hδ.le) (le_max_right _ _)
  have hp : Expected volume (fun v => |f v - g v|) (velocityL1 f g) :=
    ⟨(hf.integrable.sub hg.integrable).abs,le_rfl⟩
  refine ⟨hm,hn,?_⟩
  refine (((hp.scale (penalty_pos hc δ A).le).scale
    (show 0 ≤ δ⁻¹ ^ 3 by positivity)).trans hd).mono_ae (hm.pow_const _)
    (ae_of_all _ fun v => pow_nonneg (hn v) _) ?_
  filter_upwards [hf',hg'] with v hv hv'
  rw [surplus,mul_pow]
  exact mul_le_mul_of_nonneg_left (excess_bound hδ hc hv hv') (by positivity)

theorem slope_gap (hδ : 0 < δ) (f g : Velocity → ℝ) (v : Velocity) :
    |entropySlope f v - entropySlope g v| ≤
      δ * (quartic v + surplus δ f g v) := by
  rw [surplus,mul_add,← mul_assoc, mul_inv_cancel₀ hδ.ne',one_mul,
    entropySlope,entropySlope,add_sub_add_right_eq_sub]
  exact (sub_le_iff_le_add'.mp (le_max_left _ _))

theorem moving (h : S.Limit φ u) (hk : Controls b γ u K) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hδ : 0 < δ)
    (hd : Dual.Admissible (surplus δ (u s) (u t))) :
    Expected (full b γ).law
      (fun x => |logarithmic (u s) (u r) x - logarithmic (u t) (u r) x|) (δ * (K+K)) := by
  have hm (s : ℝ) (hs : 0 ≤ s) := logarithmic_meas (h.density s hs).measurable
    (h.density r hr).measurable
  refine (((hk.quartic hr).add (hk.dual hr hd)).scale hδ.le).mono
    (((hm s hs).sub (hm t ht)).abs) (fun _ => abs_nonneg _) (fun x => ?_)
  simp only [logarithmic,tested,← sub_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right (slope_gap hδ (u s) (u t) (before x).1)
    (abs_nonneg _)).trans_eq (by ring)

theorem fixed_bound (h : S.Limit φ u) (hk : Controls b γ u K) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hc : 0 < c) (hs' : ∀ᵐ v ∂volume, bell c A v ≤ u s v)
    (hδ : 0 < δ) :
    Expected (full b γ).law (fun x => |logarithmic (u s) (u t) x|)
      (allowance c A δ * K + δ*(K+K)) := by
  have hm := logarithmic_meas (h.density s hs).measurable (h.density t ht).measurable
  have h₁ := (hk.variation ht).scale (allowance_pos hδ c A).le
  have h₂ := ((hk.quartic ht).add (hk.cross ht hs)).scale hδ.le
  refine (h₁.add h₂).mono_ae hm.abs (ae_of_all _ fun _ => abs_nonneg _) ?_
  filter_upwards [first_ae (full b γ) hs'] with x hx
  rw [logarithmic,abs_mul]
  unfold entropySlope tested
  exact (mul_le_mul_of_nonneg_right (slope_estimate hδ hc hx)
    (abs_nonneg _)).trans_eq (by ring)

theorem logarithmic_int (h : S.Limit φ u) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (logarithmic (u s) (u t)) (full b γ).law := by
  obtain ⟨K,hk⟩ := controls h
  obtain ⟨c,hc,A,_,hl⟩ := h.fisher_solution.floor s hs
  exact (fixed_bound h hk hs ht hc (hl s ⟨hs,le_rfl⟩) zero_lt_one).integrable.mono'
    (logarithmic_meas (h.density s hs).measurable (h.density t ht).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

theorem fixed_gap (h : S.Limit φ u) (hk : Controls b γ u K) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hc : 0 < c)
    (hs' : ∀ᵐ v ∂volume, bell c A v ≤ u s v) (hδ : 0 < δ) :
    Expected (full b γ).law
      (fun x => |logarithmic (u s) (u t) x - logarithmic (u s) (u r) x|)
      (allowance c A δ * gap b γ (u t) (u r) + δ*((K+K)+(K+K))) := by
  have hm (t : ℝ) (ht : 0 ≤ t) := logarithmic_meas (h.density s hs).measurable
    (h.density t ht).measurable
  have hg : Expected (full b γ).law (fun x => |difference (u t) x - difference (u r) x|)
      (gap b γ (u t) (u r)) :=
    ⟨((h.difference_integrable ht).sub (h.difference_integrable hr)).abs,le_rfl⟩
  have h₁ := hg.scale (allowance_pos hδ c A).le
  have h₂ := (((hk.quartic ht).add (hk.cross ht hs)).add
    ((hk.quartic hr).add (hk.cross hr hs))).scale hδ.le
  refine (h₁.add h₂).mono_ae ((hm t ht).sub (hm r hr)).abs
    (ae_of_all _ fun _ => abs_nonneg _) ?_
  filter_upwards [first_ae (full b γ) hs'] with x hx
  rw [logarithmic,logarithmic,← mul_sub,abs_mul]
  have hp := (h.density s hs).nonneg (before x).1
  have hq := quartic_nn (before x).1
  have he := mul_le_mul_of_nonneg_right (slope_estimate hδ hc hx)
    (abs_nonneg (difference (u t) x - difference (u r) x))
  have hd := mul_le_mul_of_nonneg_left (abs_sub (difference (u t) x) (difference (u r) x))
    (show 0 ≤ δ*(quartic (before x).1 + u s (before x).1) by positivity)
  unfold entropySlope tested
  linarith only [he,hd]

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
