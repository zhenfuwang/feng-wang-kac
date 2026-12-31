import FengWangKac.BoltzmannHSUxContiguity
import FengWangKac.BoltzmannHSLtTests
import FengWangKac.EmpiricalChaos

/-! # From an integrated canonical square bound to uniform entropic chaos -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Viscosity Viscosity.StrongLimit JointEntropyPair Sharp Sharp.Rosenthal Sums Appendix LongTime

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
open Partial.Smoothing

theorem tensor_chaos (hp : PositiveDensity g) :
    TensorChaos (fun _ => tensorDensity g) g := by
  intro k _ ψ _ _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  rw [marginalObservable,dif_pos hm]
  apply integral_congr_ae
  filter_upwards with V
  simp only [marginalDensity,leftMarginal,Function.comp_apply,tensorDensity_joinBlocks,
    integral_const_mul,tensorDensity_mass_one hp.mass,mul_one]

theorem tensor_empirical (hp : PositiveDensity g) :
    EmpiricalConvergence (fun _ => tensorDensity g) g :=
  (tensor_chaos hp).empirical hp (fun _ _ =>
    ⟨ae_of_all _ fun V => (tensorDensity_pos hp.pos V).le,tensorDensity_mass_one hp.mass,
      fun σ => ae_of_all _ fun V => tensorDensity_permute _ V σ⟩)

theorem Contiguous.empirical {X : ∀ n, State n} (hc : Contiguous X g) (hp : PositiveDensity g) :
    EmpiricalConvergence (fun n => X n) g := by
  intro ψ hm hb ε hε
  exact hc (fun n => {V : Configuration n | ε ≤ |empiricalAverage ψ V - ∫ v, ψ v * g v|})
    (fun n => measurableSet_le measurable_const
      (((continuous_empiricalAverage hm).sub continuous_const).abs.measurable))
    (tensor_empirical hp ψ hm hb ε hε)

theorem positive_chaos (h : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hp : ∀ t ≥ 0, PositiveDensity (u t)) (he : SquareCriterion b γ u) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  apply (PairLimit.iff_empirical h hf hb hγ).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  obtain ⟨_,hz⟩ := he T hT
  exact (contiguous h hf.slice hp hT hz).empirical (hp T (mem_Ioi.mp hT).le)

/-- Integrated Hilbert-Schmidt control along a single viscosity limit implies
uniform-in-time entropic chaos for the physical non-cutoff Kac evolution. -/
theorem chaos (h : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : SquareCriterion b γ (version S φ)) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  have hp := version_limit h
  have hpos := fun t ht => version_density h (t := t) ht
  have hh := positive_chaos hp hf hb hγ hpos he
  apply (PairLimit.iff_empirical h hf hb hγ).mpr
  filter_upwards [(PairLimit.iff_empirical hp hf hb hγ).mp hh,
    ae_restrict_mem measurableSet_Ioi] with T hT hs
  exact PairLimit.empirical_congr (version_eq h (mem_Ioi.mp hs).le) hT

end FengWangKac.Boltzmann.Continuation.Fluctuation
