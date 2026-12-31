import FengWangKac.BoltzmannHSUadDual

/-! # Uniform bounds used to differentiate along a classical trajectory -/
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



def slopeAt (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) (δ t : ℝ) :=
  entropySlope (regularize u g δ t)

def pairing (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) (δ t r : ℝ) :=
  ∫ v, slopeAt u g δ t v * velocity b γ u r v

def entropyRate (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) (δ t : ℝ) :=
  pairing b γ u g δ t t

def timeEnergy (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) (δ t : ℝ) :=
  rateSquare (velocity b γ u t) (regularize u g δ t)

def testSlope (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) (δ t : ℝ)
    (v : Velocity) :=
  (1-δ) * velocity b γ u t v / regularize u g δ t v

namespace Motion
variable (H : Motion b γ u g T δ K R)
include H

theorem positive (ht : t ∈ Ioo 0 T) : PositiveDensity (u t) := by
  obtain ⟨_,_,_,_,_,hf⟩ := H.slice t ht
  exact hf.density

theorem positive' (ht : t ∈ Ioo 0 T) : PositiveDensity (regularize u g δ t) := by
  obtain ⟨_,_,_,_,_,hf⟩ := H.mixed t ht
  exact hf.density

theorem meas (ht : t ∈ Ioo 0 T) : Measurable (u t) := by
  obtain ⟨_,_,_,_,_,hf⟩ := H.slice t ht
  exact hf.continuous.measurable

theorem meas' (ht : t ∈ Ioo 0 T) : Measurable (regularize u g δ t) := by
  obtain ⟨_,_,_,_,_,hf⟩ := H.mixed t ht
  exact hf.continuous.measurable

theorem velocity_meas (ht : t ∈ Ioo 0 T) : Measurable (velocity b γ u t) :=
  (measurable_angularProjection (H.meas ht) _).mul (H.meas ht)

theorem velocity_continuous (ht : t ∈ Ioo 0 T) (v : Velocity) :
    ContinuousAt (fun r => velocity b γ u r v) t :=
  (H.continuous v).continuousAt (isOpen_Ioo.mem_nhds ht)

theorem state (ht : t ∈ Ioo 0 T) (v : Velocity) : ‖u t v‖ ≤ K * g v := by
  rw [Real.norm_of_nonneg ((H.positive ht).pos v).le]
  exact H.upper t ht v

theorem margin (ht : t ∈ Ioo 0 T) (v : Velocity) :
    K * g v ≤ (K/δ) * regularize u g δ t v := by
  have hδ := H.size.1
  have hK := H.bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.lower t ht v) (by positivity : 0 ≤ K/δ))
  exact le_of_eq (by field_simp)

theorem matched (ht : t ∈ Ioo 0 T) (v : Velocity) :
    ‖u t v‖ ≤ 2 * regularize u g δ t v := by
  rw [Real.norm_of_nonneg ((H.positive ht).pos v).le]
  exact mix_dom (H.positive ht) H.mass H.size v

theorem rate_bound (ht : t ∈ Ioo 0 T) (v : Velocity) :
    ‖rateChange (velocity b γ u t) (regularize u g δ t) v‖ ≤ (K/δ*K) * g v := by
  have hq := H.speed t ht v
  have hh := H.margin ht v
  have hp := (H.positive' ht).pos v
  rw [Real.norm_of_nonneg (rate_nonneg (H.positive' ht) _ _),rateChange,div_le_iff₀ hp,
    ← sq_abs,← Real.norm_eq_abs,sq]
  exact (mul_le_mul (hq.trans hh) hq (norm_nonneg _)
    ((norm_nonneg _).trans (hq.trans hh))).trans_eq (by ring)

theorem rate_meas (ht : t ∈ Ioo 0 T) :
    Measurable (rateChange (velocity b γ u t) (regularize u g δ t)) :=
  ((H.velocity_meas ht).pow_const _).div (H.meas' ht)

theorem rate_int (ht : t ∈ Ioo 0 T) :
    Integrable (rateChange (velocity b γ u t) (regularize u g δ t)) :=
  (H.mass.integrable.const_mul _).mono' (H.rate_meas ht).aestronglyMeasurable
    (ae_of_all _ (H.rate_bound ht))

theorem pairing_int (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 T) :
    Integrable (fun v => slopeAt u g δ t v * velocity b γ u s v) := by
  obtain ⟨_,_,_,_,_,hf⟩ := H.slice s hs
  obtain ⟨_,_,_,_,_,hh⟩ := H.mixed t ht
  exact soft_test_integrable hf hh H.folded H.soft

theorem pairing_eq (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 T) :
    pairing b γ u g δ t s =
      1/2 * ∫ x, driver (regularize u g δ t) (u s) (u s) x ∂(full b γ).law := by
  obtain ⟨_,_,_,_,_,hf⟩ := H.slice s hs
  obtain ⟨_,_,_,_,_,hh⟩ := H.mixed t ht
  have h (v : Velocity) := (H.state hs v).trans (H.margin ht v)
  exact soft_driver hf hh H.folded H.soft (driver_int (H.meas' ht) (H.positive' ht)
    (H.charge t ht) (H.meas hs) (H.meas hs) h h)

theorem entropyRate_bound (ht : t ∈ Ioo 0 T) : |entropyRate b γ u g δ t| ≤ 2*R := by
  rw [entropyRate,H.pairing_eq ht ht,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    ← Real.norm_eq_abs]
  have hh := driver_norm (H.meas' ht) (H.positive' ht) (H.charge t ht)
    (H.matched ht) (H.matched ht) zero_le_two zero_le_two
  linarith only [hh]

theorem regularize_deriv (ht : t ∈ Ioo 0 T) (v : Velocity) :
    HasDerivAt (fun r => regularize u g δ r v) ((1-δ)*velocity b γ u t v) t :=
  ((H.equation t ht v).const_mul (1-δ)).add_const _

theorem slope_deriv (ht : t ∈ Ioo 0 T) (v : Velocity) :
    HasDerivAt (fun r => slopeAt u g δ r v) (testSlope b γ u g δ t v) t :=
  ((H.regularize_deriv ht v).log ((H.positive' ht).pos v).ne').add_const _

theorem slope_bound (ht : t ∈ Ioo 0 T) (v : Velocity) : ‖testSlope b γ u g δ t v‖ ≤ K/δ := by
  have hδ : 1-δ ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [H.size.1,H.size.2]
  rw [testSlope,norm_div,norm_mul,Real.norm_of_nonneg hδ.1,
    Real.norm_of_nonneg ((H.positive' ht).pos v).le,div_le_iff₀ ((H.positive' ht).pos v)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hδ.2).trans
    ((H.speed t ht v).trans (H.margin ht v))

theorem timeEnergy_continuous : ContinuousOn (timeEnergy b γ u g δ) (Ioo (0:ℝ) T) := by
  refine continuousOn_of_dominated
    (F := fun t => rateChange (velocity b γ u t) (regularize u g δ t))
    (fun t ht => (H.rate_meas ht).aestronglyMeasurable)
    (fun t ht => ae_of_all _ (H.rate_bound ht)) (H.mass.integrable.const_mul _) ?_
  filter_upwards with v t ht
  exact (((H.velocity_continuous ht v).pow 2).div (H.regularize_deriv ht v).continuousAt
    ((H.positive' ht).pos v).ne').continuousWithinAt

end Motion

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
