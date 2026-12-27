import FengWangKac.BoltzmannLocalIntegral

/-! # A strong integral equation on one common full-measure set of velocities -/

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

open TopologicalSpace

theorem Path.solves (h : Path W L f u T c C a A) (hw : Clock W L) :
    SolvesCutoff W u T := by
  letI : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,left_mem_Icc.mpr h.time.le⟩⟩
  let d := denseSeq (Icc (0:ℝ) T)
  have h₀ : ∀ᵐ v ∂volume, ∀ i, u (d i) v = u 0 v +
      ∫ r in (0:ℝ)..(d i : ℝ), Q W (u r) (u r) v :=
    ae_all_iff.mpr fun i => h.fixed_integral hw (d i).property
  filter_upwards [h₀,(h.rate_int hw (right_mem_Icc.mpr h.time.le)).prod_left_ae]
    with v hv hi
  have hc : IntervalIntegrable (fun r => Q W (u r) (u r) v) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h.time.le).mpr hi
  have hp := intervalIntegral.continuousOn_primitive_interval' hc left_mem_uIcc
  rw [uIcc_of_le h.time.le] at hp
  have he := (denseRange_denseSeq (Icc (0:ℝ) T)).equalizer
    (h.continuous v).restrict ((continuousOn_const (c := u 0 v)).add hp).restrict (funext hv)
  intro t ht
  exact congrFun he ⟨t,ht⟩

theorem local_solution (hw : Clock W L) (hf : PositiveDensity f) (hm : Measurable f)
    (hb : TwoGaussians f c C a A) :
    ∃ T, 0 < T ∧ ∃ u, u 0 = f ∧ SolvesCutoff W u T ∧
      GaussianCurve u T (exp (-L*T)*c) (2*C) a A ∧
      (∀ v, ContinuousOn (fun t => u t v) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, velocityLaw (u t) = trajectory W L (velocityLaw f) t := by
  obtain ⟨T,u,h⟩ := path hw hf hm hb
  exact ⟨T,h.time,u,h.initial,h.solves hw,h.curve,h.continuous,h.law⟩

end Uniformization.Local

end FengWangKac.Boltzmann
