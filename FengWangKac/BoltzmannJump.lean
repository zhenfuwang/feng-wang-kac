import FengWangKac.BoltzmannParticleReversal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A common jump operator for one collision in either space

The base space can be the velocity pair or the whole particle configuration.
The jump rate is measured against the unnormalized surface measure.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

structure Jump {α : Type*} [MeasurableSpace α] (μ : Measure α) where
  flip : α × Direction ≃ᵐ α × Direction
  involution : Function.Involutive flip
  preserving : MeasurePreserving flip (μ.prod surface) (μ.prod surface)
  rate : α × Direction → ℝ
  measurable : Measurable rate
  nonneg : ∀ x, 0 ≤ rate x
  invariant : ∀ x, rate (flip x) = rate x

namespace Rate

def pair (W : Rate) : Jump (volume : Measure Pair) where
  flip := reversal
  involution := reverse_reverse
  preserving := reversal_preserving
  rate := W
  measurable := W.measurable
  nonneg := W.nonneg
  invariant := W.reverse_eq

def particle {n : ℕ} {i j : Fin n} (W : Rate) (h : i ≠ j) :
    Jump (volume : Measure (Configuration n)) where
  flip := particleReversal h
  involution := particleReversal_twice h
  preserving := particleReversal_preserving h
  rate x := W (event i j x)
  measurable := W.measurable.comp (continuous_event i j).measurable
  nonneg _ := W.nonneg _
  invariant x := by rw [event_reversal,W.reverse_eq]

end Rate

namespace Jump

variable {J : Jump μ} {L : ℝ}

def target (J : Jump μ) (x : α × Direction) := (J.flip x).1

def law (J : Jump μ) := (μ.prod surface).withDensity fun x => ENNReal.ofReal (J.rate x)

def frequency (J : Jump μ) (a : α) := ∫ σ, J.rate (a,σ) ∂surface

def move (J : Jump μ) (f : α → ℝ) (x : α × Direction) := f (J.target x) - f x.1

def generator (J : Jump μ) (f : α → ℝ) (a : α) :=
  ∫ σ, J.rate (a,σ) * J.move f (a,σ) ∂surface

structure Bounded (J : Jump μ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  integrable : ∀ a, Integrable (fun σ => J.rate (a,σ)) surface
  bound : ∀ a, J.frequency a ≤ L

theorem measurable_target (J : Jump μ) : Measurable J.target :=
  measurable_fst.comp J.flip.measurable

theorem balanced (J : Jump μ) : MeasurePreserving J.flip J.law J.law :=
  preserve_density J.preserving (fun x => congrArg ENNReal.ofReal (J.invariant x))

@[simp] theorem target_flip (J : Jump μ) (x) : J.target (J.flip x) = x.1 :=
  congrArg Prod.fst (J.involution x)

@[simp] theorem move_flip (J : Jump μ) (f : α → ℝ) (x) :
    J.move f (J.flip x) = -J.move f x := by
  rw [move,target_flip,move,neg_sub]
  rfl

theorem law_integrable (J : Jump μ) {F : α × Direction → ℝ} :
    Integrable F J.law ↔ Integrable (fun x => J.rate x * F x) (μ.prod surface) := by
  rw [law,integrable_withDensity_iff_integrable_smul' J.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (J.nonneg _),smul_eq_mul]

theorem law_integral (J : Jump μ) (F : α × Direction → ℝ) :
    (∫ x, F x ∂J.law) = ∫ x, J.rate x * F x ∂μ.prod surface := by
  rw [law,integral_withDensity_eq_integral_toReal_smul J.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (J.nonneg _),smul_eq_mul]

theorem frequency_nonneg (J : Jump μ) (a) : 0 ≤ J.frequency a :=
  integral_nonneg fun _ => J.nonneg _

theorem frequency_meas (J : Jump μ) : Measurable J.frequency :=
  J.measurable.stronglyMeasurable.integral_prod_right'.measurable

end Jump

namespace Rate

variable {n : ℕ} {i j : Fin n} {W : Rate} {L : ℝ}

theorem bounded_particle (h : i ≠ j) (hb : W.pair.Bounded L) : (W.particle h).Bounded L :=
  ⟨hb.nonneg,fun V => hb.integrable (extract i j V),fun V => hb.bound (extract i j V)⟩

@[simp] theorem pair_target (W : Rate) (x : Event) : W.pair.target x = after x :=
  before_reverse x

@[simp] theorem particle_target (W : Rate) (h : i ≠ j) (x : Attempt n) :
    (W.particle h).target x = nextState i j x := particleReversal_fst h x

end Rate
end FengWangKac.Boltzmann
