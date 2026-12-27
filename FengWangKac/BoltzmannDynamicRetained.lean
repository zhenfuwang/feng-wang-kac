import FengWangKac.BoltzmannDynamicTransfer
import FengWangKac.BoltzmannPacketThresholdRate

/-! # Integrated production obstruction for every fixed threshold without regularity of the evolution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Dynamic
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J J' : ℝ → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}

open Uniformization

def RetainedViolation (f : Velocity → ℝ) (c C : ℝ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hτ : 0 < τ) : Prop :=
  let W := largePart (full b γ) τ
  let V := speedup (largeFrequency b γ τ)
  let q := thresholdDensity b γ τ f
  Equation W (fun t => velocityLaw (q t)) ∧
    ∃ T, 0 < T ∧ ∃ u, u 0 = f ∧ SolvesCutoff W u T ∧
      (∀ t ∈ Icc 0 T, u t =ᵐ[volume] q t) ∧
      ∃ h : GaussianCurve u T (exp (-V*T)*c) (2*C) (1/512) (10^14),
        GlobalViolation h (threshold_bounded hb hγ hτ) q

theorem retained_violation (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hτ : 0 < τ) :
    RetainedViolation f c C hb hγ hτ := by
  have hw := clock_of_bound (threshold_bounded hb hγ hτ)
  have hf := h.slice.density
  have hm := h.slice.continuous.measurable
  obtain ⟨T,u,hp⟩ := Local.path hw hf hm h.slice.bounds
  obtain ⟨h₀,he,hq⟩ := h.threshold_equation hb hγ hτ
  let q := thresholdDensity b γ τ f
  have hl : velocityLaw (q 0) = velocityLaw f :=
    withDensity_congr_ae (h₀.mono fun _ hv => congrArg ENNReal.ofReal hv)
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : velocityLaw (u t) = velocityLaw (q t) :=
    (hp.law t ht).trans (density_law hw hf hm ht.1).symm
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : PositiveDensity (q t) := (hq t ht.1).1
  refine ⟨he,T,hp.time,u,hp.initial,hp.solves hw,fun t ht =>
    density_ae (hp.curve.density t ht) (hd t ht) (hi t ht),hp.curve,?_⟩
  exact (matched_violation hp.curve hp.time (hp.solves hw) h.slice.datum hp.initial
    (threshold_bounded hb hγ hτ) hi (h.threshold hb hγ hτ he hl)).global hd hi

theorem dynamic_obstruction :
    ∃ f : SchwartzMap Velocity ℝ, ∃ c C L : ℝ, Example f c C L ∧
    ∀ (b : Angular) (β : ℝ → ℝ) (ν γ l D : ℝ)
      (hb : PowerAngles b β ν (π/2) l D) (hγ : VerySoft γ),
    (∀ (u : ℝ → Velocity → ℝ) (T c' C' a A M : ℝ)
      (hu : LogSolution b γ u T c' C' a A M), u 0 = f → 0 < T →
        CutViolation hu hb.folded hγ) ∧
    ∀ (τ : ℝ) (hτ : 0 < τ), RetainedViolation f c C hb hγ hτ := by
  obtain ⟨f,c,C,L,h⟩ := example_exists
  refine ⟨f,c,C,L,h,fun _ _ _ _ _ _ hb hγ => ⟨?_,fun _ hτ => retained_violation h hb hγ hτ⟩⟩
  intro u T c' C' a A M hu h₀ ht
  exact cut_violation hu (by rw [h₀]; exact h.data) ht hb hγ

end Packets.Dynamic

end FengWangKac.Boltzmann
