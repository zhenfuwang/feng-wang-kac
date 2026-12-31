import FengWangKac.BoltzmannHSUaaDual

/-! # The negative collision score has uniformly bounded variance -/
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
open Appendix.Regularized

def variation (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  nested (full b γ) (effort f)

theorem variation_nonneg (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    0 ≤ variation b γ f v := integral_nonneg fun _ => integral_nonneg fun _ =>
  mul_nonneg ((full b γ).nonneg _) (effort_nn _ _)

theorem variation_meas (b : Angular) (γ : ℝ) (hf : Measurable f) :
    Measurable (variation b γ f) :=
  ((((full b γ).measurable.mul (effort_meas hf)).stronglyMeasurable.integral_prod_right'
    (ν := surface)).integral_prod_right' (ν := volume)).measurable

theorem variation_dual (h : S.Limit φ u) (ht : 0 ≤ t) :
    DualBound (variation b γ (u t)) (budget b γ f) := by
  intro g hm hg hn
  have hh := effort_bound h ht hm hg hn
  simp_rw [mul_comm (effort _ _)] at hh
  have hi := nested_int hh.integrable
  have he := (integral_nested hh.integrable).trans_le hh.le
  simp only [funext (nested_test _ _ _)] at hi he
  exact ⟨hi.congr (ae_of_all _ fun _ => mul_comm _ _),
    (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)).trans_le he⟩

theorem variation_square (h : S.Limit φ u) (ht : 0 ≤ t) :
    Expected volume (fun v => variation b γ (u t) v ^ 2) (budget b γ f ^ 2) :=
  square_of_dual (variation_meas b γ (h.density t ht).measurable) (variation_nonneg b γ _)
    (variation_dual h ht)

theorem rootPair_square (hf : ∀ v, 0 ≤ f v) (p : Pair) :
    product (amplitude f) (amplitude f) p ^ 2 = product f f p := by
  rw [product,product,mul_pow,amplitude,amplitude,Real.sq_sqrt (hf _),Real.sq_sqrt (hf _)]

theorem scalar_loss {y z : ℝ} (hy : 0 ≤ y) : -2*y*|z-y| ≤ z^2 - y^2 := by
  have hh := mul_le_mul_of_nonneg_left (le_abs_self (y-z)) hy
  rw [abs_sub_comm] at hh
  linarith only [sq_nonneg (z-y),hh]

theorem event_loss (hf : ∀ v, 0 ≤ f v) (x : Event) :
    (-2 * amplitude f (before x).1) * effort f x ≤ difference f x := by
  rw [effort,difference,difference,← rootPair_square hf (after x),← rootPair_square hf (before x)]
  refine le_trans ?_ (scalar_loss (mul_nonneg (root_nonneg _ _) (root_nonneg _ _)) :
    -2 * product (amplitude f) (amplitude f) (before x) *
      |product (amplitude f) (amplitude f) (after x) - product (amplitude f) (amplitude f) (before x)| ≤ _)
  unfold product
  ring_nf
  exact le_rfl

theorem gain_int (h : S.Limit φ u) (ht : 0 ≤ t) :
    Integrable (fun x => amplitude (u t) (before x).1 * effort (u t) x) (full b γ).law := by
  have hd := h.density t ht
  have hm := Real.continuous_sqrt.measurable.comp hd.measurable
  have hg : Expected volume (fun v => amplitude (u t) v ^ 2) 1 := by
    simp only [amplitude,Real.sq_sqrt (hd.nonneg _)]
    exact ⟨hd.integrable,hd.mass.le⟩
  have hh := (effort_bound h ht hm hg (root_nonneg _)).integrable
  exact hh.congr (ae_of_all _ fun _ => mul_comm _ _)

theorem flux_loss (h : S.Limit φ u) (ht : 0 ≤ t) :
    ∀ᵐ v ∂volume, -2 * amplitude (u t) v * variation b γ (u t) v ≤ flux b γ (u t) v := by
  let g := fun v => -2 * amplitude (u t) v
  let F := fun x => g (before x).1 * effort (u t) x
  have hi : Integrable F (full b γ).law := by
    unfold F g
    simp only [mul_assoc]
    exact (gain_int h ht).const_mul _
  filter_upwards [StrongLimit.nested_sub hi (h.difference_integrable ht)] with v hv
  have hp : nested (full b γ) (F - difference (u t)) v ≤ 0 :=
    integral_nonpos fun w => integral_nonpos fun σ =>
      mul_nonpos_of_nonneg_of_nonpos ((full b γ).nonneg _)
        (sub_nonpos.mpr (event_loss (h.density t ht).nonneg _))
  rw [hv,Pi.sub_apply,sub_nonpos] at hp
  unfold F at hp
  rw [nested_test] at hp
  exact hp

def negativeScore (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  max (-(flux b γ f v) / amplitude f v) 0

theorem negativeScore_meas (h : S.Limit φ u) (ht : 0 ≤ t) :
    Measurable (negativeScore b γ (u t)) := by
  have hh : Measurable (flux b γ (u t)) :=
    ((((full b γ).measurable.mul (difference_meas (h.density t ht).measurable)).stronglyMeasurable.integral_prod_right'
      (ν := surface)).integral_prod_right' (ν := volume)).measurable
  exact (hh.neg.div (Real.continuous_sqrt.measurable.comp (h.density t ht).measurable)).max
    measurable_const

theorem negativeScore_le (h : S.Limit φ u) (ht : 0 ≤ t) :
    ∀ᵐ v ∂volume, negativeScore b γ (u t) v ≤ 2 * variation b γ (u t) v := by
  filter_upwards [flux_loss h ht] with v hv
  have h₀ := variation_nonneg b γ (u t) v
  refine max_le ?_ (by positivity)
  rcases (root_nonneg (u t) v).eq_or_lt with hh|hh
  · rw [← hh,div_zero]
    positivity
  rw [div_le_iff₀ hh]
  linarith only [hv]

/-- A uniform bound for the negative part of the time derivative of the
logarithmic density, in the square norm of the instantaneous law. The displayed
integrand is the square of the negative derivative divided by the density. -/
theorem loss_square (h : S.Limit φ u) (ht : 0 ≤ t) :
    Expected volume (fun v => negativeScore b γ (u t) v ^ 2) (4 * budget b γ f ^ 2) := by
  have hh := (variation_square h ht).scale (by norm_num : (0:ℝ) ≤ 4)
  have he : ∀ᵐ v ∂volume, negativeScore b γ (u t) v ^ 2 ≤ 4 * variation b γ (u t) v ^ 2 := by
    filter_upwards [negativeScore_le h ht] with v hv
    exact (pow_le_pow_left₀ (show 0 ≤ negativeScore b γ (u t) v from le_max_right _ _) hv 2).trans_eq
      (by ring)
  have hi : Integrable (fun v => negativeScore b γ (u t) v ^ 2) :=
    hh.integrable.mono' ((negativeScore_meas h ht).pow_const 2).aestronglyMeasurable
      (he.mono fun v hv => (Real.norm_of_nonneg (sq_nonneg _)).trans_le hv)
  exact ⟨hi,(integral_mono_ae hi hh.integrable he).trans hh.le⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
