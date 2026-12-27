import FengWangKac.BoltzmannPolar

/-!
# The collision involution preserves Lebesgue volume times surface measure

The map fixes the zero-speed diagonal, including its unused angular label.
In polar coordinates the involution just swaps the two sphere variables.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

abbrev Event := Pair × Direction
abbrev events : Measure Event := volume.prod surface

def reverse (x : Event) : Event :=
  if speed x.1 = 0 then x else (outgoing x.1 x.2, incoming x.1)

theorem reverse_of_ne (h : speed p ≠ 0) (σ : Direction) :
    reverse (p,σ) = (outgoing p σ,incoming p) := if_neg h

theorem reverse_left (p : Pair) (σ : Direction) :
    (reverse (p,σ)).1 = outgoing p σ := by
  by_cases h : speed p = 0
  · rw [reverse,if_pos (show speed (p,σ).1 = 0 from h)]
    exact (unchanged (sub_eq_zero.mp (norm_eq_zero.mp h)) σ).symm
  rw [reverse_of_ne h]

theorem reverse_reverse : Function.Involutive reverse := by
  rintro ⟨p,σ⟩
  by_cases h : speed p = 0
  · simp [reverse,h]
  rw [reverse_of_ne h,reverse_of_ne (by rwa [speed_outgoing]),outgoing_twice,
    outgoing_incoming,incoming_outgoing h]

theorem measurable_reverse : Measurable reverse :=
  Measurable.ite (measurableSet_eq_fun (continuous_speed.measurable.comp measurable_fst)
    measurable_const) measurable_id
    (continuous_outgoing.measurable.prodMk (measurable_incoming.comp measurable_fst))

def reversal : Event ≃ᵐ Event where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse
  measurable_toFun := measurable_reverse
  measurable_invFun := measurable_reverse

@[simp] theorem reverse_speed (x : Event) : speed (reverse x).1 = speed x.1 := by
  rw [reverse_left,speed_outgoing]

@[simp] theorem reverse_cosine (x : Event) :
    cosine (reverse x).1 (reverse x).2 = cosine x.1 x.2 := by
  by_cases h : speed x.1 = 0
  · simp [reverse,h]
  rw [show reverse x = (outgoing x.1 x.2,incoming x.1) from if_neg h]
  exact cosine_reverse h _

abbrev Parameters := Shell × Direction × Direction
abbrev parameters : Measure Parameters := shells.prod (surface.prod surface)

def eventOf (y : Parameters) : Event := (atDirection y.1 y.2.1,y.2.2)

theorem eventOf_preserving : MeasurePreserving eventOf parameters events :=
  (shell_preserving.prod (MeasurePreserving.id surface)).comp
    (measurePreserving_prodAssoc shells surface surface).symm

theorem through_parameters {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} {S : α → α} {T : β → β}
    (hφ : MeasurePreserving φ μ ν) (hS : MeasurePreserving S μ μ)
    (hT : Measurable T) (he : T ∘ φ = φ ∘ S) : MeasurePreserving T ν ν := by
  refine ⟨hT,?_⟩
  rw [← hφ.map_eq,Measure.map_map hT hφ.measurable,he,
    ← Measure.map_map hφ.measurable hS.measurable,hS.map_eq]

theorem reversal_preserving : MeasurePreserving reversal events events := by
  have hs : MeasurePreserving (Prod.map (id : Shell → Shell) (@Prod.swap Direction Direction))
      parameters parameters :=
    (MeasurePreserving.id shells).prod Measure.measurePreserving_swap
  refine through_parameters eventOf_preserving hs measurable_reverse ?_
  funext y
  change reverse (atDirection y.1 y.2.1,y.2.2) = (atDirection y.1 y.2.2,y.2.1)
  rw [reverse_of_ne (by rw [speed_atDirection]; exact y.1.2.property.ne'),outgoing_atDirection,
    incoming_atDirection]

end FengWangKac.Boltzmann
