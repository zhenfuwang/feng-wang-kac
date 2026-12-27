import FengWangKac.BoltzmannPortionLaplace

/-! # Sharp subset moments for Maxwell particle laws with and without angular cutoff -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure (Configuration n)} {I : Finset (Fin n)}
open Sums Sharp.Rosenthal Finset

namespace GaussianDatum

theorem truncated_transform (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hl : LaplaceBound (hp.law : Measure Velocity) B)
    (hn : 2 ≤ n) (hb : b.Folded) (he : ε ∈ Ioc 0 (π/2)) (ht : 0 ≤ t) :
    JointTransform (ParticleFisher.law (hf.truncated hn hb (le_refl 0) ε t)) 1 B := by
  rw [truncated,regularized_eq hn hb _ he.1 he.2]
  exact hf.bounded_transform hp h hl (cutoff_maxwell_kernel b ε) hn
    (cutoff_frequency hb (le_refl 0) he.1 he.2) ht

theorem solution_transform (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hl : LaplaceBound (hp.law : Measure Velocity) B)
    (hn : 2 ≤ n) (hb : b.Folded) (ht : 0 ≤ t) :
    JointTransform (ParticleFisher.law (hf.solution hn hb (le_refl 0) t)) 1 B := by
  have hy := hf.law hn hb (le_refl 0) ht
  refine transform_strong_limit (U := fun _ => 1)
    (strong_limit hn hb (le_refl 0) ht (hf.initial n)) hy.integrable
    (hy.bounds.mono fun _ hv => hv.1) ?_ tendsto_const_nhds
  filter_upwards [Ioc_mem_nhdsGT (half_pos pi_pos)] with ε he
  have hx := hf.truncated_law hn hb (le_refl 0) ε ht
  exact ⟨hx.integrable,hx.bounds.mono fun _ hv => hv.1,hf.truncated_transform hp h hl hn hb he ht⟩

end GaussianDatum

def SubsetMoments (F : Configuration n → ℝ) (B : ℝ) :=
  JointTransform (ParticleFisher.law F) 1 B ∧
  ∀ s : ℝ, 0 < s → 2*B*s < 1 → ∀ I : Finset (Fin n),
    Expected (ParticleFisher.law F) (fun V => exp (s*partialEnergy I V))
      ((1-2*B*s)^(-(3*(I.card:ℝ))/2))

theorem subset_moments (hi : Integrable F)
    (ht : JointTransform (ParticleFisher.law F) 1 B) : SubsetMoments F B := by
  haveI := ParticleFisher.finite_law hi
  refine ⟨ht,fun s hs hb I => ?_⟩
  rw [← gaussianFactor_pow hb I.card]
  simpa only [one_mul] using ht.energy zero_le_one hs hb I

theorem maxwell_particle_moments (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hl : LaplaceBound (hp.law : Measure Velocity) B)
    (hn : 2 ≤ n) (hb : b.Folded) (ht : 0 ≤ t) :
    SubsetMoments (hf.solution hn hb (le_refl 0) t) B ∧
    ∀ ε ∈ Ioc 0 (π/2), SubsetMoments (hf.truncated hn hb (le_refl 0) ε t) B :=
  ⟨subset_moments (hf.law hn hb _ ht).integrable (hf.solution_transform hp h hl hn hb ht),
    fun ε he => subset_moments (hf.truncated_law hn hb _ ε ht).integrable
      (hf.truncated_transform hp h hl hn hb he ht)⟩

end FengWangKac.Boltzmann
