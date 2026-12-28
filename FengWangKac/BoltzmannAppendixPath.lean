import FengWangKac.BoltzmannAppendixAbsolute
import FengWangKac.FiniteTime

/-! # A common comparison class for regular and positive-time classical solutions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

/-- The first trajectory in the comparison may have constants depending on the
left endpoint of the comparison interval. Only the second trajectory enters
the growth coefficient. -/
structure Path (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T L : ℝ) : Prop where
  time : 0 ≤ T
  second : ∀ t ∈ Icc 0 T, Second (2*4) (u t) L
  nonneg : ∀ t ∈ Icc 0 T, ∀ v, 0 ≤ u t v
  continuous : ∀ v, ContinuousOn (fun t => u t v) (Icc 0 T)
  equation : ∀ v, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => u s v)
    (collision (full b γ) (u t) (u t) v) t

def rhs (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  collision (full b γ) (u t) (u t)

theorem rhs_measurable (b : Angular) (γ : ℝ) (hm : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (rhs b γ u)) := by
  let g := fun (z : ((ℝ × Velocity) × Velocity) × Direction) =>
    (((z.1.1.2,z.1.2) : Pair),z.2)
  have hg : Measurable g := by unfold g; fun_prop
  have ht : Measurable (fun z : ((ℝ × Velocity) × Velocity) × Direction => z.1.1.1) := by
    fun_prop
  have ho := continuous_outgoing.measurable.comp hg
  have hr := continuous_outgoing.measurable.comp
    ((measurable_fst.prodMk measurable_mirror_axis).comp hg)
  have hi := (hm.comp (ht.prodMk hg.fst.fst)).mul (hm.comp (ht.prodMk hg.fst.snd))
  have hw := ((full b γ).measurable.comp hg).mul
    ((((hm.comp (ht.prodMk ho.fst)).mul (hm.comp (ht.prodMk ho.snd))).sub hi).add
      (((hm.comp (ht.prodMk hr.fst)).mul (hm.comp (ht.prodMk hr.snd))).sub hi))
  have hp := measurable_const (a := (1/2:ℝ)) |>.mul
    (hw.stronglyMeasurable.integral_prod_right' (ν := surface)).measurable
  exact (hp.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem Path.measurable (h : Path b γ u T L) : Measurable (Function.uncurry (freeze u T)) := by
  have ht : ∀ t : ℝ, min T (max t 0) ∈ Icc 0 T :=
    fun t => ⟨le_min h.time (le_max_right _ _),min_le_left _ _⟩
  refine measurable_uncurry_of_continuous_of_measurable (fun v => ?_)
    (fun t => (h.second _ (ht t)).continuous.measurable)
  exact (h.continuous v).comp_continuous (continuous_const.min
    (continuous_id.max continuous_const)) ht

theorem Path.integrable (h : Path b γ u T L) (ht : t ∈ Icc 0 T) :
    Integrable (u t) := (h.second t ht).integrable (by decide)

theorem Path.bound (h : Path b γ u T L) (hb : b.Folded) (hγ : VerySoft γ)
    (t : ℝ) (v : Velocity) :
    ‖rhs b γ (freeze u T) t v‖ ≤ L*L*price 4 b γ * tail 4 v := by
  have hf := h.second (min T (max t 0)) ⟨le_min h.time (le_max_right _ _),min_le_left _ _⟩
  rw [Real.norm_eq_abs]
  exact hf.collision_bound hf hb hγ (fun _ => le_rfl) le_rfl v

theorem Path.interval (h : Path b γ u T L) (hb : b.Folded) (hγ : VerySoft γ) (v : Velocity)
    (t : ℝ) : IntervalIntegrable (fun r => rhs b γ (freeze u T) r v) volume 0 t := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := L*L*price 4 b γ * tail 4 v) measure_Ioc_lt_top.ne).mono'
    ((rhs_measurable b γ h.measurable).comp (measurable_id.prodMk
      (measurable_const (a := v)))).aestronglyMeasurable
    (ae_of_all _ fun r => h.bound hb hγ r v)

end Appendix

end FengWangKac.Boltzmann
