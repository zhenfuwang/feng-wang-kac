import FengWangKac.BoltzmannVelocitySlices
import FengWangKac.BoltzmannUniformHard

/-! # Pointwise references obtained from Gaussian bounds holding a.e. at each time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}

structure GaussianBoundsAE (u : ℝ → Velocity → ℝ) (c C a A : ℝ) : Prop where
  lower_pos : 0 < c
  upper_pos : 0 < C
  decay : 0 < a
  exponent : 0 < A
  measurable : Measurable (Function.uncurry u)
  mass : ∀ t, 0 ≤ t → (∫ v, u t v) = 1
  bounds : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ∈ Icc (bell c A v) (bell C a v)

def boundedRepresentative (u : ℝ → Velocity → ℝ) (c C a A : ℝ) (t : ℝ) (v : Velocity) :=
  max (bell c A v) (min (bell C a v) (u t v))

namespace GaussianBoundsAE

theorem compatible (h : GaussianBoundsAE u c C a A) (v : Velocity) :
    bell c A v ≤ bell C a v := by
  have hl : Continuous (bell c A) := by unfold bell; fun_prop
  have hu : Continuous (bell C a) := by unfold bell; fun_prop
  have hh : (fun v => min (bell c A v) (bell C a v)) =ᵐ[volume] bell c A :=
    (h.bounds 0 le_rfl).mono fun _ hv => min_eq_left (hv.1.trans hv.2)
  exact min_eq_left_iff.mp (congrFun (Measure.eq_of_ae_eq hh (hl.min hu) hl) v)

theorem eq_ae (h : GaussianBoundsAE u c C a A) (ht : 0 ≤ t) :
    u t =ᵐ[volume] boundedRepresentative u c C a A t := by
  filter_upwards [h.bounds t ht] with v hv
  rw [boundedRepresentative,min_eq_right hv.2,max_eq_right hv.1]

theorem curve (h : GaussianBoundsAE u c C a A) (ht : 0 ≤ T) :
    GaussianCurve (boundedRepresentative u c C a A) T c C a A := by
  have hb (t : ℝ) : TwoGaussians (boundedRepresentative u c C a A t) c C a A :=
    ⟨h.lower_pos,h.upper_pos,h.decay,h.exponent,fun _ => le_max_left _ _,
      fun v => max_le (h.compatible v) (min_le_left _ _)⟩
  refine ⟨ht,?_,fun t ht => ⟨(hb t).pos,
    (integral_congr_ae (h.eq_ae ht.1).symm).trans (h.mass t ht.1)⟩,fun t _ => hb t⟩
  exact Measurable.max (by unfold bell; fun_prop)
    (Measurable.min (by unfold bell; fun_prop) h.measurable)

theorem reference (h : GaussianBoundsAE u c C a A)
    (hq : ∀ T, 0 ≤ T → SolvesCutoff (full b γ) u T)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    GlobalReference (full b γ) (boundedRepresentative u c C a A) c C a A := by
  refine ⟨fun _ ht => h.curve ht,fun T ht => ?_⟩
  have hu := h.curve ht
  have he := fun t (ht : t ∈ Icc 0 T) => h.eq_ae ht.1
  have hc := (hq T ht).continuous_slices ht h.measurable hu.measurable he
    (hu.hard_interval hb hγ hγ')
  apply (hq T ht).congr h.measurable hu.measurable
  refine uniform_slices ht h.measurable hu.measurable he hc ?_
  filter_upwards [hc] with v hv
  have hm : Continuous (fun z : ℝ => max (bell c A v) (min (bell C a v) z)) := by fun_prop
  exact hm.comp_continuousOn hv

end GaussianBoundsAE
end FengWangKac.Boltzmann
