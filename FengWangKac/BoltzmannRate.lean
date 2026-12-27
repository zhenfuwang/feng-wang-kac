import FengWangKac.BoltzmannSphere
import FengWangKac.BoltzmannReversal

/-!
# Reversible collision rates

Rates are densities relative to surface measure. They can include restrictions
by collision invariants. No finiteness assumption on their angular integral
is used for the two changes of variables.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

open scoped ENNReal

def exchange : Event ≃ᵐ Event where
  toFun x := (x.1.swap,-x.2)
  invFun x := (x.1.swap,-x.2)
  left_inv x := by simp
  right_inv x := by simp
  measurable_toFun := (measurable_swap.comp measurable_fst).prodMk measurable_snd.neg
  measurable_invFun := (measurable_swap.comp measurable_fst).prodMk measurable_snd.neg

theorem exchange_preserving : MeasurePreserving exchange events events :=
  (Measure.measurePreserving_swap (μ := (volume : Measure Velocity)) (ν := volume)).prod antipodal

def before (x : Event) := x.1
def after (x : Event) := outgoing x.1 x.2

@[simp] theorem before_reverse (x : Event) : before (reversal x) = after x :=
  reverse_left _ _

@[simp] theorem after_reverse (x : Event) : after (reversal x) = before x := by
  rw [← before_reverse]
  exact congrArg before (reverse_reverse _)

@[simp] theorem before_exchange (x : Event) : before (exchange x) = (before x).swap := rfl

@[simp] theorem after_exchange (x : Event) : after (exchange x) = (after x).swap :=
  outgoing_swap _ _

structure Rate where
  value : Event → ℝ
  measurable : Measurable value
  nonneg : ∀ x, 0 ≤ value x
  reverse_eq : ∀ x, value (reversal x) = value x
  exchange_eq : ∀ x, value (exchange x) = value x

instance : CoeFun Rate (fun _ => Event → ℝ) := ⟨Rate.value⟩

def isotropic (K : ℝ × ℝ → ℝ) (hm : Measurable K) (hp : ∀ z, 0 ≤ K z) : Rate where
  value x := if speed x.1 = 0 then 0 else K (speed x.1,cosine x.1 x.2)
  measurable := Measurable.ite
    (measurableSet_eq_fun (continuous_speed.measurable.comp measurable_fst) measurable_const)
    measurable_const (hm.comp ((continuous_speed.measurable.comp measurable_fst).prodMk
      measurable_cosine))
  nonneg x := by split <;> [exact le_rfl; exact hp _]
  reverse_eq x := by
    change (if speed (reverse x).1 = 0 then 0 else
      K (speed (reverse x).1,cosine (reverse x).1 (reverse x).2)) = _
    rw [reverse_speed,reverse_cosine]
  exchange_eq x := by
    change (if speed x.1.swap = 0 then 0 else K (speed x.1.swap,cosine x.1.swap (-x.2))) = _
    rw [speed_swap]
    split
    · rfl
    · next h => rw [cosine_swap h]

theorem preserve_density {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α ≃ᵐ α} (ht : MeasurePreserving T μ μ) {w : α → ℝ≥0∞}
    (hw : ∀ x, w (T x) = w x) : MeasurePreserving T (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨T.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply T.measurable hs,withDensity_apply _ (T.measurable hs),
    withDensity_apply _ hs,← ht.setLIntegral_comp_preimage_emb T.measurableEmbedding w s]
  simp only [hw]

namespace Rate

def law (W : Rate) := events.withDensity (fun x => ENNReal.ofReal (W x))

theorem reverse_preserving (W : Rate) : MeasurePreserving reversal W.law W.law :=
  preserve_density reversal_preserving (fun x => congrArg ENNReal.ofReal (W.reverse_eq x))

theorem exchange_preserving (W : Rate) : MeasurePreserving exchange W.law W.law :=
  preserve_density Boltzmann.exchange_preserving (fun x => congrArg ENNReal.ofReal (W.exchange_eq x))

theorem reverse_integral (W : Rate) (H : Pair → Pair → ℝ) :
    (∫ x, H (after x) (before x) ∂W.law) = ∫ x, H (before x) (after x) ∂W.law := by
  simpa only [before_reverse,after_reverse] using
    W.reverse_preserving.integral_comp' (fun x => H (before x) (after x))

theorem exchange_integral (W : Rate) (H : Pair → Pair → ℝ) :
    (∫ x, H (before x).swap (after x).swap ∂W.law) = ∫ x, H (before x) (after x) ∂W.law := by
  simpa only [before_exchange,after_exchange] using
    W.exchange_preserving.integral_comp' (fun x => H (before x) (after x))

end Rate
end FengWangKac.Boltzmann
