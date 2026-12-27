import FengWangKac.BoltzmannLocalExpansion

/-! # A jointly measurable local density representing the global probability solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Uniformization.Local
open JointEntropyPair Sharp Sharp.Rosenthal Sums

variable {n j : ℕ} {W : Rate} {a A c C B D d K L M R T r s t : ℝ}
variable {u : ℝ → Velocity → ℝ} {f g ψ : Velocity → ℝ} {v w : Velocity}
variable {P J : Pair → ℝ} {p : Pair} {μ ν : Measure Velocity}
variable {ρ : ℕ → Measure Velocity} {F : ℕ → Velocity → ℝ}
variable {H : Set Velocity} {S : Set Pair} {σ : Direction}

structure Path (W : Rate) (L : ℝ) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ)
    (T c C a A : ℝ) : Prop where
  time : 0 < T
  curve : GaussianCurve u T c C a A
  initial : u 0 = f
  law : ∀ t ∈ Icc 0 T, velocityLaw (u t) = trajectory W L (velocityLaw f) t
  continuous : ∀ v, ContinuousOn (fun t => u t v) (Icc 0 T)

theorem density_of_law (hm : Measurable f) (hb : TwoGaussians f c C a A)
    (hp : IsProbabilityMeasure (velocityLaw f)) : PositiveDensity f := by
  have hf : ∀ v, 0 < f v := fun v =>
    (mul_pos hb.lower_pos (exp_pos _)).trans_le (hb.lower v)
  have h : Ceiling f C a :=
    ⟨hm,fun v => (hf v).le,hb.upper_pos,hb.decay,hb.upper⟩
  refine ⟨hf,?_⟩
  simpa only [measureReal_univ_eq_one,setIntegral_univ] using
    (Packets.law_mass h.int h.nonneg MeasurableSet.univ).symm

theorem slice_measurable (hm : Measurable (Function.uncurry u)) (t : ℝ) : Measurable (u t) :=
  hm.comp (show Measurable (fun v : Velocity => (t,v)) from measurable_prodMk_left)

theorem path (hw : Clock W L) (hf : PositiveDensity f) (hm : Measurable f)
    (hb : TwoGaussians f c C a A) :
    ∃ T, ∃ u, Path W L f u T (exp (-L*T)*c) (2*C) a A := by
  have hc : Ceiling f C a :=
    ⟨hm,fun v => (hf.pos v).le,hb.upper_pos,hb.decay,hb.upper⟩
  obtain ⟨D,hd,F,h₀,hF,hμ⟩ := trees hw hc
  obtain ⟨T,h⟩ := window hw hF hd
  let u := freeze (expansion L F) T
  have he (t) (ht : t ∈ Icc 0 T) : u t = expansion L F t := freeze_eq _ ht
  have hl (t) (ht : t ∈ Icc 0 T) : velocityLaw (u t) = trajectory W L (velocityLaw f) t :=
    (congrArg velocityLaw (he t ht)).trans (h.law hμ ht)
  have hu (t) (ht : t ∈ Icc 0 T) :
      TwoGaussians (u t) (exp (-L*T)*c) (2*C) a A := by
    rw [he t ht]
    exact h.bounds (by rwa [h₀]) ht
  refine ⟨T,u,h.time,⟨h.time.le,h.measurable,?_,hu⟩,?_,hl,fun v =>
    (h.continuous v).congr fun t ht => congrFun (he t ht) v⟩
  · intro t ht
    haveI := velocityLaw_prob hf
    have hm' := slice_measurable (u := u) h.measurable t
    refine density_of_law hm' (hu t ht) ?_
    rw [hl t ht]
    exact trajectory_prob hw ht.1
  · rw [he 0 (left_mem_Icc.mpr h.time.le),expansion_zero,h₀]

end Uniformization.Local

end FengWangKac.Boltzmann
