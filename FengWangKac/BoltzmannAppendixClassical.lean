import FengWangKac.BoltzmannAppendixTrace

/-! # Comparison for classical solutions smooth only on positive time strips -/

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

/-- Only two derivatives and one polynomial weight are needed from rapid decay. -/
structure Classical (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T : ℝ) : Prop where
  trace : Trace u
  positive_time : ∀ t ∈ Ioc 0 T, ∀ v, 0 ≤ u t v
  continuous : ∀ v, ContinuousOn (fun t => u t v) (Ioc 0 T)
  decay : ∀ s ∈ Ioc 0 T, ∃ L, ∀ t ∈ Icc s T, Jet 8 2 (u t) L
  equation : ∀ v, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => u s v)
    (collision (full b γ) (u t) (u t) v) t

theorem jet_of_two (hf : ContDiff ℝ 2 f) (h₀ : ∀ v, |f v| ≤ L * tail 8 v)
    (h₁ : ∀ v, ‖fderiv ℝ f v‖ ≤ L * tail 8 v)
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ L * tail 8 v) :
    Jet 8 2 f L := by
  have hd := contDiff_one_iff_fderiv.mp (hf.fderiv_right (m := 1) (by norm_num))
  rw [Jet,Jet,Jet]
  exact ⟨hf.differentiable (by norm_num),fun v => (Real.norm_eq_abs _).trans_le (h₀ v),
    hd.1,h₁,hd.2,h₂⟩

theorem Classical.interior (h : Classical b γ u T) (ht : t ≤ T) :
    Interior b γ u t := by
  refine ⟨h.trace,fun s r hs hsr hr => ?_⟩
  have hrT := hr.trans ht
  obtain ⟨L,hL⟩ := h.decay s ⟨hs,hsr.trans hrT⟩
  have hm : MapsTo (fun d => s+d) (Icc 0 (r-s)) (Ioc 0 T) :=
    fun _ hd => ⟨hs.trans_le (add_time hd).1,(add_time hd).2.trans hrT⟩
  refine ⟨_,sub_nonneg.mpr hsr,fun d hd =>
    (hL (s+d) ⟨(add_time hd).1,(hm hd).2⟩).second,
    fun _ hd => h.positive_time _ (hm hd),
    fun v => (h.continuous v).comp (continuous_const.add continuous_id).continuousOn hm,
    fun v d hd => ?_⟩
  exact shifted_derivative (h.equation v _ ⟨by linarith [hd.1],by linarith [hd.2]⟩)

theorem Classical.compare (h : Classical b γ u T) (hq : LogSolution b γ q t c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (he : u 0 = q 0) (ht : t ≤ T) :
    EqOn u q (Icc 0 t) :=
  fun _ hr => compare_regular (h.interior ht) hq hb hγ he hr

theorem ClassicalFlow_classical (hu : ClassicalFlow b γ u T L) :
    Classical b γ u T := by
  have hp : Path b γ u T (Decay.jetCost 12 L) := by
    refine ⟨hu.time.le,fun _ ht => (hu.second ht).lower (show 2*4 ≤ 2*6 by decide),hu.nonneg,fun v t ht =>
      (hu.equation t ht v).continuousWithinAt,fun v t ht => ?_⟩
    exact (hu.equation t (Ioo_subset_Icc_self ht) v).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨hp.trace hu.time,fun _ ht => hu.nonneg _ (Ioc_subset_Icc_self ht),
    fun v => (hp.continuous v).mono Ioc_subset_Icc_self,fun s hs => ?_,hp.equation⟩
  refine ⟨L,fun t ht => ?_⟩
  have hj := (hu.smooth t ⟨hs.1.le.trans ht.1,ht.2⟩).lower.lower
  have he (v : Velocity) := mul_le_mul_of_nonneg_left
    (tail_anti (show 8 ≤ 24 by decide) v) hj.nonneg
  rw [Jet,Jet,Jet]
  exact ⟨hj.smooth,fun v => (hj.value v).trans (he v),hj.derivative.smooth,
    fun v => (hj.derivative.value v).trans (he v),hj.derivative.derivative.continuous,
    fun v => (hj.derivative.derivative.value v).trans (he v)⟩

end Appendix

end FengWangKac.Boltzmann
