import FengWangKac.BoltzmannWeightedTest

/-! # An unbounded one-label multiplier on the collision measure -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}

def angularMean (W : Rate) (g : Event → ℝ) :=
  rowMean surface (fun z => W z * g z)

def velocityMean (W : Rate) (g : Event → ℝ) := rowMean volume (angularMean W g)

theorem weighted_twice {u v : Event → ℝ} (hu : Integrable u events)
    (hv : Integrable v events) (hn : ∀ᵐ z ∂events, 0 ≤ u z + v z)
    (ha : Measurable a) (hb : Integrable (fun z => a z.1.1 * v z) events) :
    (Integrable (fun z => a z.1.1 * u z) events ↔
      Integrable (fun x => a x * rowMean volume (rowMean surface u) x)) ∧
    (Integrable (fun z => a z.1.1 * u z) events →
      (∫ z, a z.1.1 * u z ∂events) = ∫ x, a x * rowMean volume (rowMean surface u) x) := by
  have h₁ := weighted_signed hu hv hn (ha.comp measurable_fst) hb
  have h₂ : ∀ᵐ p ∂(volume : Measure Velocity).prod volume,
      0 ≤ rowMean surface u p + rowMean surface v p := by
    filter_upwards [Measure.ae_ae_of_ae_prod hn,hu.prod_right_ae,hv.prod_right_ae]
      with p hp hi hj
    rw [rowMean,rowMean,← integral_add hi hj]
    exact integral_nonneg_of_ae hp
  have h₃ := weighted_signed (μ := (volume : Measure Velocity)) (ν := volume)
    (u := rowMean surface u) (v := rowMean surface v) hu.integral_prod_left
    hv.integral_prod_left h₂ ha (weighted_row (a := a ∘ Prod.fst) hb).1
  refine ⟨h₁.trans h₃,fun hi => ?_⟩
  exact (weighted_row (a := a ∘ Prod.fst) hi).2.trans
    (weighted_row (μ := (volume : Measure Velocity)) (ν := volume)
      (u := rowMean surface u) (a := a) (h₁.mp hi)).2

theorem weighted_event {u v : Event → ℝ} (hu : Integrable u W.pair.law)
    (hv : Integrable v W.pair.law) (hn : ∀ z, 0 ≤ u z + v z)
    (ha : Measurable a) (hb : Integrable (fun z => a z.1.1 * v z) W.pair.law) :
    (Integrable (fun z => a z.1.1 * u z) W.pair.law ↔
      Integrable (fun x => a x * velocityMean W u x)) ∧
    (Integrable (fun z => a z.1.1 * u z) W.pair.law →
      (∫ z, a z.1.1 * u z ∂W.pair.law) = ∫ x, a x * velocityMean W u x) := by
  have h (g : Event → ℝ) (z : Event) :
      W.pair.rate z * (a z.1.1 * g z) = a z.1.1 * (W.pair.rate z * g z) := mul_left_comm _ _ _
  simp only [Jump.law_integrable,Jump.law_integral,h] at hb ⊢
  exact weighted_twice (W.pair.law_integrable.mp hu) (W.pair.law_integrable.mp hv)
    (ae_of_all _ fun z => by
      rw [← mul_add]
      exact mul_nonneg (W.nonneg _) (hn _)) ha hb

def incomingMass (f : Velocity → ℝ) (z : Event) := product f f (before z)
def outgoingMass (f : Velocity → ℝ) (z : Event) := product f f (after z)
def massChange (f : Velocity → ℝ) (z : Event) := outgoingMass f z - incomingMass f z

theorem massChange_move (W : Rate) (f : Velocity → ℝ) :
    massChange f = W.pair.move (product f f) := by
  funext z
  rw [Jump.move,Rate.pair_target]
  rfl

theorem massChange_mean (W : Rate) (f : Velocity → ℝ) : velocityMean W (massChange f) =
    Q W f f := by
  rw [massChange_move W]
  rfl

theorem incoming_int (hb : W.pair.Bounded L) (hf : PositiveDensity f) :
    Integrable (incomingMass f) W.pair.law :=
  hb.source (f := product f f) (hf.integrable.mul_prod hf.integrable)

theorem outgoing_int (hb : W.pair.Bounded L) (hf : PositiveDensity f) :
    Integrable (outgoingMass f) W.pair.law := by
  have he := hb.target (f := product f f) (hf.integrable.mul_prod hf.integrable)
  simp only [Rate.pair_target] at he
  exact he

end FengWangKac.Boltzmann
